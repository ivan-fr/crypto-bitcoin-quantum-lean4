/*
 * Independent Strict C99 Verifier for crypto-bitcoin-quantum-lean4 (v1.0.0)
 * Compile: cc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_btc_quantum_qasm c99/verify_btc_quantum_qasm.c
 *
 * Directly parses and verifies all 42 executable OpenQASM 2.0 circuits:
 *   1. All 20 0-ancilla 32-qubit SHA-256 linear-layer .qasm circuits over all
 *      32 basis vectors in GF(2)^32 (universal proof over 2^32 inputs), exact
 *      CNOT count, and exact true quantum CNOT DAG depth.
 *   2. Exact cyclotomic ring Z[omega][1/2] dynamic simulator (zero floats!)
 *      executing all 14 1-bit SHA-256/RIPEMD-160 gadget .qasm files (compute +
 *      0-T measurement uncompute with exact Born P=1/2 on both branches) AND
 *      gidney_mod4_adder_td1.qasm across all 256 inputs x 8 measurement branches.
 *   3. Exact OpenQASM 2.0 AST parser & 3-depth DAG verifier (width, T-count,
 *      T-depth, CNOT, Meas, logicalDepth, dynamicDepthParallel, qasmQiskitDepth)
 *      across all 22 gadget .qasm files, rejecting stubbed uncompute gates and
 *      any out-of-bounds qreg/creg indices.
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_QUBITS 1024
#define MAX_GATES_DEF 16
#define MAX_GATE_BODY 32
#define MAX_OPS 32768
#define MAX_TERMS 128

typedef enum {
    OP_X, OP_Z, OP_H, OP_S, OP_SDG, OP_T, OP_TDG, OP_CX, OP_CZ,
    OP_MEASURE, OP_IF_X, OP_IF_CZ
} OpKind;

typedef struct {
    OpKind kind;
    int q0;
    int q1;
    int cidx;
} Op;

typedef struct {
    char name[64];
    int nparams;
    int nbody;
    OpKind body_kind[MAX_GATE_BODY];
    int body_p0[MAX_GATE_BODY];
    int body_p1[MAX_GATE_BODY];
} GateDef;

typedef struct {
    int width;
    int creg_size;
    int has_perm;
    int perm[32];
    int nops;
    Op ops[MAX_OPS];
} QasmCircuit;

typedef struct {
    int width;
    int t_count;
    int t_depth;
    int cnot;
    int meas;
    int logical_depth;
    int dynamic_depth_parallel;
    int qasm_qiskit_depth;
} QasmMetrics;

/* ---------------- Exact Z[omega][1/2] Cyclotomic Sparse Statevector ---------------- */

typedef struct {
    int64_t a, b, c, d;
} Cyc8;

typedef struct {
    int denom_pow;
    int nterms;
    uint32_t idx[MAX_TERMS];
    Cyc8 amp[MAX_TERMS];
} SparseState;

static int cyc_is_zero(Cyc8 x) {
    return x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0;
}

static Cyc8 cyc_add(Cyc8 x, Cyc8 y) {
    Cyc8 r = {x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d};
    return r;
}

static Cyc8 cyc_neg(Cyc8 x) {
    Cyc8 r = {-x.a, -x.b, -x.c, -x.d};
    return r;
}

static Cyc8 cyc_mul_omega(Cyc8 x) {
    Cyc8 r = {-x.d, x.a, x.b, x.c};
    return r;
}

static Cyc8 cyc_mul_omega_inv(Cyc8 x) {
    Cyc8 r = {x.b, x.c, x.d, -x.a};
    return r;
}

static Cyc8 cyc_mul_i(Cyc8 x) {
    Cyc8 r = {-x.c, -x.d, x.a, x.b};
    return r;
}

static Cyc8 cyc_mul_neg_i(Cyc8 x) {
    Cyc8 r = {x.c, x.d, -x.a, -x.b};
    return r;
}

static Cyc8 cyc_mul_sqrt2(Cyc8 x) {
    Cyc8 r = {x.b - x.d, x.a + x.c, x.b + x.d, x.c - x.a};
    return r;
}

static void state_init_basis(SparseState *st, uint32_t basis_idx) {
    st->denom_pow = 0;
    st->nterms = 1;
    st->idx[0] = basis_idx;
    st->amp[0].a = 1; st->amp[0].b = 0; st->amp[0].c = 0; st->amp[0].d = 0;
}

static int state_insert(SparseState *st, uint32_t k, Cyc8 v) {
    if (cyc_is_zero(v)) return 1;
    for (int i = 0; i < st->nterms; ++i) {
        if (st->idx[i] == k) {
            st->amp[i] = cyc_add(st->amp[i], v);
            if (cyc_is_zero(st->amp[i])) {
                for (int j = i + 1; j < st->nterms; ++j) {
                    st->idx[j - 1] = st->idx[j];
                    st->amp[j - 1] = st->amp[j];
                }
                st->nterms--;
            }
            return 1;
        }
    }
    if (st->nterms >= MAX_TERMS) return 0;
    st->idx[st->nterms] = k;
    st->amp[st->nterms] = v;
    st->nterms++;
    return 1;
}

static void state_normalize(SparseState *st) {
    while (st->denom_pow > 0 && st->nterms > 0) {
        int all_even = 1;
        for (int i = 0; i < st->nterms; ++i) {
            Cyc8 v = st->amp[i];
            if ((v.a & 1) || (v.b & 1) || (v.c & 1) || (v.d & 1)) {
                all_even = 0;
                break;
            }
        }
        if (!all_even) break;
        for (int i = 0; i < st->nterms; ++i) {
            st->amp[i].a /= 2;
            st->amp[i].b /= 2;
            st->amp[i].c /= 2;
            st->amp[i].d /= 2;
        }
        st->denom_pow--;
    }
}

static int state_apply_op(SparseState *st, const Op *op, int meas_outcome, int *born_half_ok) {
    SparseState next;
    next.denom_pow = st->denom_pow;
    next.nterms = 0;

    switch (op->kind) {
        case OP_X: {
            uint32_t mask = 1u << op->q0;
            for (int i = 0; i < st->nterms; ++i) {
                if (!state_insert(&next, st->idx[i] ^ mask, st->amp[i])) return 0;
            }
            *st = next;
            return 1;
        }
        case OP_Z:
            for (int i = 0; i < st->nterms; ++i)
                if ((st->idx[i] >> op->q0) & 1u) st->amp[i] = cyc_neg(st->amp[i]);
            return 1;
        case OP_S:
            for (int i = 0; i < st->nterms; ++i)
                if ((st->idx[i] >> op->q0) & 1u) st->amp[i] = cyc_mul_i(st->amp[i]);
            return 1;
        case OP_SDG:
            for (int i = 0; i < st->nterms; ++i)
                if ((st->idx[i] >> op->q0) & 1u) st->amp[i] = cyc_mul_neg_i(st->amp[i]);
            return 1;
        case OP_T:
            for (int i = 0; i < st->nterms; ++i)
                if ((st->idx[i] >> op->q0) & 1u) st->amp[i] = cyc_mul_omega(st->amp[i]);
            return 1;
        case OP_TDG:
            for (int i = 0; i < st->nterms; ++i)
                if ((st->idx[i] >> op->q0) & 1u) st->amp[i] = cyc_mul_omega_inv(st->amp[i]);
            return 1;
        case OP_H: {
            uint32_t mask = 1u << op->q0;
            next.denom_pow = st->denom_pow + 1;
            for (int i = 0; i < st->nterms; ++i) {
                Cyc8 sv = cyc_mul_sqrt2(st->amp[i]);
                if ((st->idx[i] >> op->q0) & 1u) {
                    if (!state_insert(&next, st->idx[i] ^ mask, sv)) return 0;
                    if (!state_insert(&next, st->idx[i], cyc_neg(sv))) return 0;
                } else {
                    if (!state_insert(&next, st->idx[i], sv)) return 0;
                    if (!state_insert(&next, st->idx[i] ^ mask, sv)) return 0;
                }
            }
            state_normalize(&next);
            *st = next;
            return 1;
        }
        case OP_CX: {
            uint32_t mask = 1u << op->q1;
            for (int i = 0; i < st->nterms; ++i) {
                uint32_t k = st->idx[i];
                if ((k >> op->q0) & 1u) k ^= mask;
                if (!state_insert(&next, k, st->amp[i])) return 0;
            }
            *st = next;
            return 1;
        }
        case OP_CZ:
            for (int i = 0; i < st->nterms; ++i)
                if (((st->idx[i] >> op->q0) & 1u) && ((st->idx[i] >> op->q1) & 1u))
                    st->amp[i] = cyc_neg(st->amp[i]);
            return 1;
        case OP_MEASURE: {
            int64_t u0 = 0, v0 = 0, u1 = 0, v1 = 0;
            for (int i = 0; i < st->nterms; ++i) {
                Cyc8 x = st->amp[i];
                int64_t nu = x.a*x.a + x.b*x.b + x.c*x.c + x.d*x.d;
                int64_t nv = x.a*x.b + x.b*x.c + x.c*x.d - x.d*x.a;
                if ((st->idx[i] >> op->q0) & 1u) { u1 += nu; v1 += nv; }
                else { u0 += nu; v0 += nv; }
            }
            if (!(u0 == u1 && v0 == 0 && v1 == 0 && u0 > 0)) {
                *born_half_ok = 0;
            }
            for (int i = 0; i < st->nterms; ++i) {
                int bit = (int)((st->idx[i] >> op->q0) & 1u);
                if (bit == meas_outcome) {
                    if (!state_insert(&next, st->idx[i], st->amp[i])) return 0;
                }
            }
            state_normalize(&next);
            *st = next;
            return 1;
        }
        case OP_IF_X:
            if (meas_outcome == 1) {
                Op xop = {OP_X, op->q0, -1, -1};
                return state_apply_op(st, &xop, meas_outcome, born_half_ok);
            }
            return 1;
        case OP_IF_CZ:
            if (meas_outcome == 1) {
                Op czop = {OP_CZ, op->q0, op->q1, -1};
                return state_apply_op(st, &czop, meas_outcome, born_half_ok);
            }
            return 1;
    }
    return 0;
}

static int state_is_branch_basis(const SparseState *st, uint32_t target, int num_meas) {
    if (st->nterms != 1 || st->idx[0] != target) return 0;
    int half = num_meas / 2;
    Cyc8 a = st->amp[0];
    if ((num_meas & 1) == 0) {
        return st->denom_pow == half && a.a == 1 && a.b == 0 && a.c == 0 && a.d == 0;
    } else {
        return st->denom_pow == half + 1 && a.a == 0 && a.b == 1 && a.c == 0 && a.d == -1;
    }
}

/* ---------------- Strict OpenQASM 2.0 Parser ---------------- */

static void trim_str(char *s) {
    char *p = s;
    while (*p && isspace((unsigned char)*p)) p++;
    if (p != s) memmove(s, p, strlen(p) + 1);
    size_t n = strlen(s);
    while (n > 0 && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
}

static void copy_cstr(char *dst, size_t cap, const char *src) {
    if (cap == 0) return;
    size_t n = strlen(src);
    if (n >= cap) n = cap - 1;
    memcpy(dst, src, n);
    dst[n] = '\0';
}

static int parse_prim_kind(const char *name, OpKind *out, int *arity) {
    if (strcmp(name, "x") == 0) { *out = OP_X; *arity = 1; return 1; }
    if (strcmp(name, "z") == 0) { *out = OP_Z; *arity = 1; return 1; }
    if (strcmp(name, "h") == 0) { *out = OP_H; *arity = 1; return 1; }
    if (strcmp(name, "s") == 0) { *out = OP_S; *arity = 1; return 1; }
    if (strcmp(name, "sdg") == 0) { *out = OP_SDG; *arity = 1; return 1; }
    if (strcmp(name, "t") == 0) { *out = OP_T; *arity = 1; return 1; }
    if (strcmp(name, "tdg") == 0) { *out = OP_TDG; *arity = 1; return 1; }
    if (strcmp(name, "cx") == 0) { *out = OP_CX; *arity = 2; return 1; }
    if (strcmp(name, "cz") == 0) { *out = OP_CZ; *arity = 2; return 1; }
    return 0;
}

static int parse_q_index(const char *tok, int width, int *idx_out) {
    int idx = -1;
    char trailing = '\0';
    if (sscanf(tok, "q[%d]%c", &idx, &trailing) != 1) return 0;
    if (idx < 0 || idx >= width) return 0;
    *idx_out = idx;
    return 1;
}

static int parse_qasm_file(const char *path, QasmCircuit *circ) {
    FILE *fp = fopen(path, "r");
    if (!fp) {
        fprintf(stderr, "[ERROR] Cannot open QASM file: %s\n", path);
        return 0;
    }
    memset(circ, 0, sizeof(*circ));
    for (int i = 0; i < 32; ++i) circ->perm[i] = i;

    GateDef gdefs[MAX_GATES_DEF];
    int ngdefs = 0;
    int saw_header = 0;
    int saw_qreg = 0;
    char line[1024];

    while (fgets(line, sizeof(line), fp)) {
        trim_str(line);
        if (line[0] == '\0') continue;
        if (strncmp(line, "//", 2) == 0) {
            /* Check for perm[r] metadata comment */
            char *p = strstr(line, "perm[r]");
            if (p) {
                char *lb = strchr(p, '[');
                if (lb) {
                    lb = strchr(lb + 1, '[');
                }
                if (lb) {
                    int cnt = 0;
                    char *cur = lb + 1;
                    while (cnt < 32) {
                        while (*cur && (*cur == ' ' || *cur == ',')) cur++;
                        if (!isdigit((unsigned char)*cur)) break;
                        circ->perm[cnt++] = (int)strtol(cur, &cur, 10);
                    }
                    if (cnt == 32) circ->has_perm = 1;
                }
            }
            continue;
        }
        if (strcmp(line, "OPENQASM 2.0;") == 0) {
            saw_header = 1;
            continue;
        }
        if (strcmp(line, "include \"qelib1.inc\";") == 0) {
            continue;
        }
        if (strncmp(line, "qreg ", 5) == 0) {
            int n = -1;
            char tr = '\0';
            if (sscanf(line, "qreg q[%d];%c", &n, &tr) != 1 || n <= 0 || n > MAX_QUBITS) {
                fprintf(stderr, "[ERROR] Invalid qreg in %s: %s\n", path, line);
                fclose(fp);
                return 0;
            }
            circ->width = n;
            saw_qreg = 1;
            continue;
        }
        if (strncmp(line, "creg ", 5) == 0) {
            int n = -1;
            char tr = '\0';
            if (sscanf(line, "creg m[%d];%c", &n, &tr) != 1 || n <= 0 || n > 64) {
                fprintf(stderr, "[ERROR] Invalid creg in %s: %s\n", path, line);
                fclose(fp);
                return 0;
            }
            circ->creg_size = n;
            continue;
        }
        if (strncmp(line, "gate ", 5) == 0) {
            /* Reject stubbed uncompute gate definitions! */
            char gname[64];
            if (sscanf(line + 5, "%63s", gname) != 1) {
                fclose(fp);
                return 0;
            }
            if (strstr(gname, "_dg") != NULL || strstr(gname, "uncomp") != NULL || strstr(gname, "dag") != NULL) {
                fprintf(stderr, "[ERROR] Forbidden stubbed uncompute gate definition '%s' in %s\n", gname, path);
                fclose(fp);
                return 0;
            }
            char *lb = strchr(line, '{');
            char *rb = strrchr(line, '}');
            if (!lb || !rb || rb <= lb || ngdefs >= MAX_GATES_DEF) {
                fprintf(stderr, "[ERROR] Malformed gate definition in %s\n", path);
                fclose(fp);
                return 0;
            }
            GateDef *gd = &gdefs[ngdefs++];
            memset(gd, 0, sizeof(*gd));
            copy_cstr(gd->name, sizeof(gd->name), gname);

            char param_buf[256];
            char *pstart = strstr(line + 5, gname) + strlen(gname);
            size_t plen = (size_t)(lb - pstart);
            if (plen >= sizeof(param_buf)) { fclose(fp); return 0; }
            memcpy(param_buf, pstart, plen);
            param_buf[plen] = '\0';
            trim_str(param_buf);

            char pnames[8][32];
            int np = 0;
            char *tok = strtok(param_buf, ",");
            while (tok && np < 8) {
                trim_str(tok);
                copy_cstr(pnames[np++], 32, tok);
                tok = strtok(NULL, ",");
            }
            gd->nparams = np;

            char body_buf[512];
            size_t blen = (size_t)(rb - lb - 1);
            if (blen >= sizeof(body_buf)) { fclose(fp); return 0; }
            memcpy(body_buf, lb + 1, blen);
            body_buf[blen] = '\0';

            char *stmt = strtok(body_buf, ";");
            while (stmt) {
                trim_str(stmt);
                if (stmt[0] != '\0') {
                    char opname[32], rest[128];
                    if (sscanf(stmt, "%31s %127[^\n]", opname, rest) != 2) {
                        fclose(fp); return 0;
                    }
                    OpKind pk;
                    int ar = 0;
                    if (!parse_prim_kind(opname, &pk, &ar)) {
                        fprintf(stderr, "[ERROR] Unknown primitive '%s' in gate %s\n", opname, gname);
                        fclose(fp); return 0;
                    }
                    if (gd->nbody >= MAX_GATE_BODY) { fclose(fp); return 0; }
                    gd->body_kind[gd->nbody] = pk;
                    char a0[32] = {0}, a1[32] = {0};
                    if (ar == 1) {
                        copy_cstr(a0, sizeof(a0), rest); trim_str(a0);
                    } else {
                        char *comma = strchr(rest, ',');
                        if (!comma) { fclose(fp); return 0; }
                        *comma = '\0';
                        copy_cstr(a0, sizeof(a0), rest); trim_str(a0);
                        copy_cstr(a1, sizeof(a1), comma + 1); trim_str(a1);
                    }
                    int i0 = -1, i1 = -1;
                    for (int k = 0; k < np; ++k) {
                        if (strcmp(a0, pnames[k]) == 0) i0 = k;
                        if (ar == 2 && strcmp(a1, pnames[k]) == 0) i1 = k;
                    }
                    if (i0 < 0 || (ar == 2 && i1 < 0)) { fclose(fp); return 0; }
                    gd->body_p0[gd->nbody] = i0;
                    gd->body_p1[gd->nbody] = i1;
                    gd->nbody++;
                }
                stmt = strtok(NULL, ";");
            }
            continue;
        }

        if (!saw_qreg) {
            fprintf(stderr, "[ERROR] Statement before qreg in %s\n", path);
            fclose(fp);
            return 0;
        }

        if (strncmp(line, "measure ", 8) == 0) {
            int qi = -1, ci = -1;
            char tr = '\0';
            if (sscanf(line, "measure q[%d] -> m[%d];%c", &qi, &ci, &tr) != 2) {
                fprintf(stderr, "[ERROR] Malformed measure in %s: %s\n", path, line);
                fclose(fp); return 0;
            }
            if (qi < 0 || qi >= circ->width || ci < 0 || ci >= circ->creg_size) {
                fprintf(stderr, "[ERROR] Out-of-bounds measure q[%d]->m[%d] in %s (width=%d, creg=%d)\n",
                        qi, ci, path, circ->width, circ->creg_size);
                fclose(fp); return 0;
            }
            if (circ->nops >= MAX_OPS) { fclose(fp); return 0; }
            Op op = {OP_MEASURE, qi, -1, ci};
            circ->ops[circ->nops++] = op;
            continue;
        }

        if (strncmp(line, "if ", 3) == 0) {
            int val = -1, q0 = -1, q1 = -1;
            char tr = '\0';
            if (sscanf(line, "if (m == %d) x q[%d];%c", &val, &q0, &tr) == 2) {
                if (val != 1 || circ->creg_size <= 0 || q0 < 0 || q0 >= circ->width) {
                    fprintf(stderr, "[ERROR] Invalid if-x in %s: %s\n", path, line);
                    fclose(fp); return 0;
                }
                if (circ->nops >= MAX_OPS) { fclose(fp); return 0; }
                Op op = {OP_IF_X, q0, -1, 0};
                circ->ops[circ->nops++] = op;
                continue;
            }
            if (sscanf(line, "if (m == %d) cz q[%d],q[%d];%c", &val, &q0, &q1, &tr) == 3) {
                if (val != 1 || circ->creg_size <= 0 || q0 < 0 || q0 >= circ->width ||
                    q1 < 0 || q1 >= circ->width || q0 == q1) {
                    fprintf(stderr, "[ERROR] Invalid if-cz in %s: %s\n", path, line);
                    fclose(fp); return 0;
                }
                if (circ->nops >= MAX_OPS) { fclose(fp); return 0; }
                Op op = {OP_IF_CZ, q0, q1, 0};
                circ->ops[circ->nops++] = op;
                continue;
            }
            fprintf(stderr, "[ERROR] Unsupported if-statement in %s: %s\n", path, line);
            fclose(fp); return 0;
        }

        /* Primitive or custom gate invocation */
        size_t len = strlen(line);
        if (line[len - 1] != ';') {
            fprintf(stderr, "[ERROR] Missing semicolon in %s: %s\n", path, line);
            fclose(fp); return 0;
        }
        line[len - 1] = '\0';
        char gname[64], rest[256];
        if (sscanf(line, "%63s %255[^\n]", gname, rest) != 2) {
            fprintf(stderr, "[ERROR] Unparseable line in %s: %s\n", path, line);
            fclose(fp); return 0;
        }

        int qargs[8];
        int nq = 0;
        char *tok = strtok(rest, ",");
        while (tok && nq < 8) {
            trim_str(tok);
            if (!parse_q_index(tok, circ->width, &qargs[nq])) {
                fprintf(stderr, "[ERROR] Out-of-bounds or invalid qubit '%s' in %s (width=%d)\n",
                        tok, path, circ->width);
                fclose(fp); return 0;
            }
            nq++;
            tok = strtok(NULL, ",");
        }

        OpKind pk;
        int ar = 0;
        if (parse_prim_kind(gname, &pk, &ar)) {
            if (nq != ar || (ar == 2 && qargs[0] == qargs[1])) {
                fprintf(stderr, "[ERROR] Arity/wire error for '%s' in %s\n", gname, path);
                fclose(fp); return 0;
            }
            if (circ->nops >= MAX_OPS) { fclose(fp); return 0; }
            Op op = {pk, qargs[0], (ar == 2 ? qargs[1] : -1), -1};
            circ->ops[circ->nops++] = op;
            continue;
        }

        int found = 0;
        for (int g = 0; g < ngdefs; ++g) {
            if (strcmp(gdefs[g].name, gname) == 0) {
                found = 1;
                if (nq != gdefs[g].nparams) {
                    fprintf(stderr, "[ERROR] Gate '%s' param mismatch in %s\n", gname, path);
                    fclose(fp); return 0;
                }
                for (int b = 0; b < gdefs[g].nbody; ++b) {
                    if (circ->nops >= MAX_OPS) { fclose(fp); return 0; }
                    Op op;
                    op.kind = gdefs[g].body_kind[b];
                    op.q0 = qargs[gdefs[g].body_p0[b]];
                    op.q1 = (gdefs[g].body_p1[b] >= 0 ? qargs[gdefs[g].body_p1[b]] : -1);
                    op.cidx = -1;
                    circ->ops[circ->nops++] = op;
                }
                break;
            }
        }
        if (!found) {
            fprintf(stderr, "[ERROR] Unknown gate '%s' in %s\n", gname, path);
            fclose(fp); return 0;
        }
    }

    fclose(fp);
    if (!saw_header || !saw_qreg) {
        fprintf(stderr, "[ERROR] Missing OPENQASM 2.0 header or qreg in %s\n", path);
        return 0;
    }
    return 1;
}

static int max_int(int a, int b) { return a > b ? a : b; }

static void compute_metrics(const QasmCircuit *circ, QasmMetrics *m) {
    memset(m, 0, sizeof(*m));
    m->width = circ->width;

    int q_t[MAX_QUBITS] = {0};
    int q_log[MAX_QUBITS] = {0};
    int q_par[MAX_QUBITS] = {0};
    int q_qis[MAX_QUBITS] = {0};
    int c_par = 0;
    int c_qis = 0;

    for (int i = 0; i < circ->nops; ++i) {
        Op op = circ->ops[i];
        if (op.kind == OP_T || op.kind == OP_TDG) {
            m->t_count++;
            q_t[op.q0]++;
        } else if (op.kind == OP_CX) {
            m->cnot++;
            int mt = max_int(q_t[op.q0], q_t[op.q1]);
            q_t[op.q0] = q_t[op.q1] = mt;
        } else if (op.kind == OP_CZ || op.kind == OP_IF_CZ) {
            int mt = max_int(q_t[op.q0], q_t[op.q1]);
            q_t[op.q0] = q_t[op.q1] = mt;
        }

        if (op.kind == OP_MEASURE) {
            m->meas++;
            q_log[op.q0]++;
            int mp = max_int(q_par[op.q0], c_par) + 1;
            q_par[op.q0] = mp;
            c_par = mp;
            int mq = max_int(q_qis[op.q0], c_qis) + 1;
            q_qis[op.q0] = mq;
            c_qis = mq;
        } else if (op.kind == OP_IF_X) {
            q_log[op.q0]++;
            int mp = max_int(q_par[op.q0], c_par) + 1;
            q_par[op.q0] = mp;
            int mq = max_int(q_qis[op.q0], c_qis) + 1;
            q_qis[op.q0] = mq;
            c_qis = mq;
        } else if (op.kind == OP_IF_CZ) {
            int ml = max_int(q_log[op.q0], q_log[op.q1]) + 1;
            q_log[op.q0] = q_log[op.q1] = ml;
            int mp = max_int(max_int(q_par[op.q0], q_par[op.q1]), c_par) + 1;
            q_par[op.q0] = q_par[op.q1] = mp;
            int mq = max_int(max_int(q_qis[op.q0], q_qis[op.q1]), c_qis) + 1;
            q_qis[op.q0] = q_qis[op.q1] = mq;
            c_qis = mq;
        } else if (op.q1 >= 0) {
            int ml = max_int(q_log[op.q0], q_log[op.q1]) + 1;
            q_log[op.q0] = q_log[op.q1] = ml;
            int mp = max_int(q_par[op.q0], q_par[op.q1]) + 1;
            q_par[op.q0] = q_par[op.q1] = mp;
            int mq = max_int(q_qis[op.q0], q_qis[op.q1]) + 1;
            q_qis[op.q0] = q_qis[op.q1] = mq;
        } else {
            q_log[op.q0]++;
            q_par[op.q0]++;
            q_qis[op.q0]++;
        }
    }

    int td = 0, ld = 0, pd = c_par, qd = c_qis;
    for (int q = 0; q < circ->width; ++q) {
        if (q_t[q] > td) td = q_t[q];
        if (q_log[q] > ld) ld = q_log[q];
        if (q_par[q] > pd) pd = q_par[q];
        if (q_qis[q] > qd) qd = q_qis[q];
    }
    m->t_depth = td;
    m->logical_depth = ld;
    m->dynamic_depth_parallel = pd;
    m->qasm_qiskit_depth = qd;
}

/* ---------------- FIPS 180-4 SHA-256 Linear Maps ---------------- */

static uint32_t rotr32(uint32_t x, unsigned k) {
    return (x >> k) | (x << (32u - k));
}

static uint32_t eval_sha256_linear_spec(const char *map_name, uint32_t x) {
    if (strcmp(map_name, "Sigma0") == 0) return rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22);
    if (strcmp(map_name, "Sigma1") == 0) return rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25);
    if (strcmp(map_name, "sigma0") == 0) return rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3);
    if (strcmp(map_name, "sigma1") == 0) return rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10);
    return 0;
}

static int verify_linear_qasm(const char *path, const char *map_name, int is_inv,
                              int exp_cnot, int exp_qdepth) {
    QasmCircuit circ;
    if (!parse_qasm_file(path, &circ)) return 0;
    if (circ.width != 32) {
        fprintf(stderr, "[FAIL] %s width=%d != 32\n", path, circ.width);
        return 0;
    }
    QasmMetrics m;
    compute_metrics(&circ, &m);
    if (m.cnot != exp_cnot || m.logical_depth != exp_qdepth || m.t_count != 0 || m.meas != 0) {
        fprintf(stderr, "[FAIL] %s metrics mismatch: got (cnot=%d, qdepth=%d), exp (%d, %d)\n",
                path, m.cnot, m.logical_depth, exp_cnot, exp_qdepth);
        return 0;
    }
    /* Validate perm is a bijection on 0..31 */
    int seen[32] = {0};
    for (int r = 0; r < 32; ++r) {
        int q = circ.perm[r];
        if (q < 0 || q >= 32 || seen[q]) {
            fprintf(stderr, "[FAIL] %s invalid perm\n", path);
            return 0;
        }
        seen[q] = 1;
    }
    /* Verify all 32 standard basis vectors e_0 .. e_31 (= universal proof over GF(2)^32) */
    for (int i = 0; i < 32; ++i) {
        uint32_t x = 1u << i;
        uint32_t inp = is_inv ? eval_sha256_linear_spec(map_name, x) : x;
        uint32_t v = inp;
        for (int k = 0; k < circ.nops; ++k) {
            if (circ.ops[k].kind != OP_CX) {
                fprintf(stderr, "[FAIL] Non-CNOT gate in linear circuit %s\n", path);
                return 0;
            }
            if ((v >> circ.ops[k].q0) & 1u) {
                v ^= (1u << circ.ops[k].q1);
            }
        }
        uint32_t out = 0;
        for (int r = 0; r < 32; ++r) {
            if ((v >> circ.perm[r]) & 1u) out |= (1u << r);
        }
        uint32_t expected = is_inv ? x : eval_sha256_linear_spec(map_name, x);
        if (out != expected) {
            fprintf(stderr, "[FAIL] %s basis e_%d mismatch: got 0x%08x != exp 0x%08x\n",
                    path, i, out, expected);
            return 0;
        }
    }
    return 1;
}

/* ---------------- Exact Z[omega][1/2] Gadget Verification ---------------- */

static int eval_1bit_spec(const char *kind, int x, int y, int z) {
    if (strcmp(kind, "ch") == 0 || strcmp(kind, "f1") == 0) return (x & y) ^ ((1 ^ x) & z);
    if (strcmp(kind, "maj") == 0) return (x & y) ^ (x & z) ^ (y & z);
    if (strcmp(kind, "f0") == 0) return x ^ y ^ z;
    if (strcmp(kind, "f2") == 0) return (x | (1 ^ y)) ^ z;
    if (strcmp(kind, "f3") == 0) return (x & z) | (y & (1 ^ z));
    if (strcmp(kind, "f4") == 0) return x ^ (y | (1 ^ z));
    return 0;
}

static int verify_1bit_gadget_qasm(const char *path, const char *kind, int is_uncomp,
                                   int exp_w, int exp_t, int exp_td, int exp_meas,
                                   int exp_ld, int exp_dd, int exp_qd) {
    QasmCircuit circ;
    if (!parse_qasm_file(path, &circ)) return 0;
    QasmMetrics m;
    compute_metrics(&circ, &m);
    if (m.width != exp_w || m.t_count != exp_t || m.t_depth != exp_td || m.meas != exp_meas ||
        m.logical_depth != exp_ld || m.dynamic_depth_parallel != exp_dd || m.qasm_qiskit_depth != exp_qd) {
        fprintf(stderr, "[FAIL] %s metrics mismatch: got W=%d T=%d TD=%d M=%d D=(%d,%d,%d)\n",
                path, m.width, m.t_count, m.t_depth, m.meas,
                m.logical_depth, m.dynamic_depth_parallel, m.qasm_qiskit_depth);
        return 0;
    }

    int branches = (m.meas > 0) ? 2 : 1;
    for (int xyz = 0; xyz < 8; ++xyz) {
        int x = xyz & 1, y = (xyz >> 1) & 1, z = (xyz >> 2) & 1;
        uint32_t expected = is_uncomp ? (uint32_t)xyz : ((uint32_t)xyz | ((uint32_t)eval_1bit_spec(kind, x, y, z) << 3));
        for (int b = 0; b < branches; ++b) {
            SparseState st;
            state_init_basis(&st, (uint32_t)xyz);
            int born_ok = 1;
            for (int k = 0; k < circ.nops; ++k) {
                if (!state_apply_op(&st, &circ.ops[k], b, &born_ok)) {
                    fprintf(stderr, "[FAIL] %s state overflow\n", path);
                    return 0;
                }
            }
            if (!born_ok || !state_is_branch_basis(&st, expected, m.meas)) {
                fprintf(stderr, "[FAIL] %s Z[omega][1/2] mismatch on input %d branch %d (born_ok=%d)\n",
                        path, xyz, b, born_ok);
                return 0;
            }
        }
    }
    return 1;
}

static int verify_mod4_adder_qasm(const char *path) {
    QasmCircuit circ;
    if (!parse_qasm_file(path, &circ)) return 0;
    QasmMetrics m;
    compute_metrics(&circ, &m);
    if (m.width != 12 || m.t_count != 12 || m.t_depth != 3 || m.cnot != 45 || m.meas != 3 ||
        m.logical_depth != 50 || m.dynamic_depth_parallel != 57 || m.qasm_qiskit_depth != 60) {
        fprintf(stderr, "[FAIL] %s metrics mismatch\n", path);
        return 0;
    }
    for (uint32_t a = 0; a < 16; ++a) {
        for (uint32_t b = 0; b < 16; ++b) {
            uint32_t init = a | (b << 4);
            uint32_t out = a | (((a + b) & 15u) << 4);
            for (int mbits = 0; mbits < 8; ++mbits) {
                SparseState st;
                state_init_basis(&st, init);
                int born_ok = 1;
                int meas_idx = 0;
                int cur_m = 0;
                for (int k = 0; k < circ.nops; ++k) {
                    if (circ.ops[k].kind == OP_MEASURE) {
                        cur_m = (mbits >> meas_idx) & 1;
                        meas_idx++;
                    }
                    if (!state_apply_op(&st, &circ.ops[k], cur_m, &born_ok)) {
                        fprintf(stderr, "[FAIL] %s state overflow\n", path);
                        return 0;
                    }
                }
                if (!born_ok || !state_is_branch_basis(&st, out, 3)) {
                    fprintf(stderr, "[FAIL] %s mismatch on a=%u b=%u mbits=%d\n", path, a, b, mbits);
                    return 0;
                }
            }
        }
    }
    return 1;
}

static int verify_large_gadget_ast(const char *path, int exp_w, int exp_t, int exp_td,
                                   int exp_cnot, int exp_meas, int exp_ld, int exp_dd, int exp_qd) {
    QasmCircuit circ;
    if (!parse_qasm_file(path, &circ)) return 0;
    QasmMetrics m;
    compute_metrics(&circ, &m);
    if (m.width != exp_w || m.t_count != exp_t || m.t_depth != exp_td ||
        m.cnot != exp_cnot || m.meas != exp_meas ||
        m.logical_depth != exp_ld || m.dynamic_depth_parallel != exp_dd || m.qasm_qiskit_depth != exp_qd) {
        fprintf(stderr, "[FAIL] %s AST mismatch: got W=%d T=%d TD=%d CX=%d M=%d D=(%d,%d,%d), exp W=%d T=%d TD=%d CX=%d M=%d D=(%d,%d,%d)\n",
                path, m.width, m.t_count, m.t_depth, m.cnot, m.meas,
                m.logical_depth, m.dynamic_depth_parallel, m.qasm_qiskit_depth,
                exp_w, exp_t, exp_td, exp_cnot, exp_meas, exp_ld, exp_dd, exp_qd);
        return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    /* Optional single-file CLI hooks for automated negative tamper testing */
    if (argc == 7 && strcmp(argv[1], "--check-linear") == 0) {
        int ok = verify_linear_qasm(argv[2], argv[3], atoi(argv[4]), atoi(argv[5]), atoi(argv[6]));
        return ok ? 0 : 1;
    }
    if (argc == 12 && strcmp(argv[1], "--check-1bit") == 0) {
        int ok = verify_1bit_gadget_qasm(argv[2], argv[3], atoi(argv[4]),
                                         atoi(argv[5]), atoi(argv[6]), atoi(argv[7]), atoi(argv[8]),
                                         atoi(argv[9]), atoi(argv[10]), atoi(argv[11]));
        return ok ? 0 : 1;
    }
    if (argc == 3 && strcmp(argv[1], "--check-mod4") == 0) {
        return verify_mod4_adder_qasm(argv[2]) ? 0 : 1;
    }

    printf("=== Independent Strict C99 OpenQASM 2.0 & Z[omega][1/2] Verifier ===\n");

    struct { const char *path; const char *map; int inv; int cnot; int qd; } lin_tests[20] = {
        {"qasm/linear/sha256_big_sigma0_min_cnot.qasm", "Sigma0", 0, 87, 37},
        {"qasm/linear/sha256_big_sigma0_min_depth.qasm", "Sigma0", 0, 101, 19},
        {"qasm/linear/sha256_big_sigma0_strict_id_min_cnot.qasm", "Sigma0", 0, 166, 45},
        {"qasm/linear/sha256_big_sigma0_strict_id_min_depth.qasm", "Sigma0", 0, 226, 30},
        {"qasm/linear/sha256_big_sigma0_inv_strict_id.qasm", "Sigma0", 1, 166, 45},
        {"qasm/linear/sha256_big_sigma1_min_cnot.qasm", "Sigma1", 0, 99, 27},
        {"qasm/linear/sha256_big_sigma1_min_depth.qasm", "Sigma1", 0, 104, 14},
        {"qasm/linear/sha256_big_sigma1_strict_id_min_cnot.qasm", "Sigma1", 0, 166, 42},
        {"qasm/linear/sha256_big_sigma1_strict_id_min_depth.qasm", "Sigma1", 0, 244, 32},
        {"qasm/linear/sha256_big_sigma1_inv_strict_id.qasm", "Sigma1", 1, 166, 42},
        {"qasm/linear/sha256_small_sigma0_min_cnot.qasm", "sigma0", 0, 90, 32},
        {"qasm/linear/sha256_small_sigma0_min_depth.qasm", "sigma0", 0, 97, 17},
        {"qasm/linear/sha256_small_sigma0_strict_id_min_cnot.qasm", "sigma0", 0, 141, 37},
        {"qasm/linear/sha256_small_sigma0_strict_id_min_depth.qasm", "sigma0", 0, 194, 29},
        {"qasm/linear/sha256_small_sigma0_inv_strict_id.qasm", "sigma0", 1, 141, 37},
        {"qasm/linear/sha256_small_sigma1_min_cnot.qasm", "sigma1", 0, 70, 31},
        {"qasm/linear/sha256_small_sigma1_min_depth.qasm", "sigma1", 0, 101, 15},
        {"qasm/linear/sha256_small_sigma1_strict_id_min_cnot.qasm", "sigma1", 0, 140, 31},
        {"qasm/linear/sha256_small_sigma1_strict_id_min_depth.qasm", "sigma1", 0, 186, 24},
        {"qasm/linear/sha256_small_sigma1_inv_strict_id.qasm", "sigma1", 1, 140, 31}
    };

    for (int i = 0; i < 20; ++i) {
        if (!verify_linear_qasm(lin_tests[i].path, lin_tests[i].map, lin_tests[i].inv,
                                lin_tests[i].cnot, lin_tests[i].qd)) {
            return 1;
        }
    }
    printf("[PASS] 20/20 SHA-256 linear OpenQASM 2.0 circuits verified over GF(2)^32 (exact CNOT & quantum DAG depth).\n");

    struct { const char *path; const char *kind; int unc; int w, t, td, m, ld, dd, qd; } g1[14] = {
        {"qasm/gadgets/sha256_ch_1bit_td1.qasm", "ch", 0, 5, 4, 1, 0, 15, 15, 15},
        {"qasm/gadgets/sha256_ch_1bit_uncomp.qasm", "ch", 1, 5, 4, 1, 1, 19, 20, 21},
        {"qasm/gadgets/sha256_maj_1bit_td1.qasm", "maj", 0, 5, 4, 1, 0, 17, 17, 17},
        {"qasm/gadgets/sha256_maj_1bit_uncomp.qasm", "maj", 1, 5, 4, 1, 1, 23, 25, 26},
        {"qasm/gadgets/ripemd160_f0_1bit_td1.qasm", "f0", 0, 4, 0, 0, 0, 3, 3, 3},
        {"qasm/gadgets/ripemd160_f0_1bit_uncomp.qasm", "f0", 1, 4, 0, 0, 0, 6, 6, 6},
        {"qasm/gadgets/ripemd160_f1_1bit_td1.qasm", "f1", 0, 5, 4, 1, 0, 15, 15, 15},
        {"qasm/gadgets/ripemd160_f1_1bit_uncomp.qasm", "f1", 1, 5, 4, 1, 1, 19, 20, 21},
        {"qasm/gadgets/ripemd160_f2_1bit_td1.qasm", "f2", 0, 5, 4, 1, 0, 16, 16, 16},
        {"qasm/gadgets/ripemd160_f2_1bit_uncomp.qasm", "f2", 1, 5, 4, 1, 1, 21, 22, 23},
        {"qasm/gadgets/ripemd160_f3_1bit_td1.qasm", "f3", 0, 5, 4, 1, 0, 15, 15, 15},
        {"qasm/gadgets/ripemd160_f3_1bit_uncomp.qasm", "f3", 1, 5, 4, 1, 1, 19, 20, 21},
        {"qasm/gadgets/ripemd160_f4_1bit_td1.qasm", "f4", 0, 5, 4, 1, 0, 16, 16, 16},
        {"qasm/gadgets/ripemd160_f4_1bit_uncomp.qasm", "f4", 1, 5, 4, 1, 1, 21, 22, 23}
    };

    for (int i = 0; i < 14; ++i) {
        if (!verify_1bit_gadget_qasm(g1[i].path, g1[i].kind, g1[i].unc,
                                     g1[i].w, g1[i].t, g1[i].td, g1[i].m,
                                     g1[i].ld, g1[i].dd, g1[i].qd)) {
            return 1;
        }
    }
    printf("[PASS] 14/14 1-bit SHA-256 & RIPEMD-160 gadget .qasm files verified via exact Z[omega][1/2] simulation (Born P=1/2).\n");

    if (!verify_mod4_adder_qasm("qasm/gadgets/gidney_mod4_adder_td1.qasm")) return 1;
    printf("[PASS] gidney_mod4_adder_td1.qasm verified across all 256 inputs x 8 measurement branches (2,048 dynamic executions).\n");

    struct { const char *path; int w, t, td, cx, m, ld, dd, qd; } large[7] = {
        {"qasm/gadgets/sha256_ch_32bit_td1.qasm", 160, 128, 1, 416, 0, 15, 15, 15},
        {"qasm/gadgets/sha256_maj_32bit_td1.qasm", 160, 128, 1, 480, 0, 17, 17, 17},
        {"qasm/gadgets/gidney_mod32_adder_td1.qasm", 96, 124, 31, 493, 31, 498, 589, 620},
        {"qasm/gadgets/gidney_mod32_adder_compact.qasm", 95, 124, 32, 369, 31, 405, 496, 527},
        {"qasm/gadgets/gidney_mod32_csa_td1.qasm", 190, 124, 1, 561, 0, 20, 20, 20},
        {"qasm/gadgets/gidney_mod32_csa_compact.qasm", 159, 124, 2, 437, 0, 17, 17, 17},
        {"qasm/gadgets/sha256_round_csa_td1.qasm", 926, 1248, 36, 5248, 62, 591, 831, 894}
    };

    for (int i = 0; i < 7; ++i) {
        if (!verify_large_gadget_ast(large[i].path, large[i].w, large[i].t, large[i].td,
                                     large[i].cx, large[i].m, large[i].ld, large[i].dd, large[i].qd)) {
            return 1;
        }
    }
    printf("[PASS] 7/7 32-bit & full-round OpenQASM 2.0 ASTs verified (including sha256_round_csa_td1 W=926, T=1248, TD=36).\n");
    printf("[PASS] ALL 42/42 OpenQASM 2.0 CIRCUITS VERIFIED BY STRICT C99!\n");
    return 0;
}
