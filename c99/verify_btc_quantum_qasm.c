/*
 * Independent Strict C99 Verifier for crypto-bitcoin-quantum-lean4 (v1.2.1)
 * Compile: cc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_btc_quantum_qasm c99/verify_btc_quantum_qasm.c
 *
 * Directly parses and FUNCTIONALLY verifies ALL 42 executable OpenQASM 2.0 circuits:
 *   1. All 20 0-ancilla 32-qubit SHA-256 linear-layer .qasm circuits over all
 *      32 basis vectors in GF(2)^32 (universal proof over 2^32 inputs), exact
 *      CNOT count, and exact true quantum CNOT DAG depth.
 *   2. Exact cyclotomic ring Z[omega][1/2] dynamic simulator (zero floats!)
 *      executing all 14 1-bit SHA-256/RIPEMD-160 gadget .qasm files (compute +
 *      0-T measurement uncompute with exact Born P=1/2 on both branches) AND
 *      gidney_mod4_adder_td1.qasm across all 256 inputs x 8 measurement branches.
 *   3. Exact OpenQASM 2.0 AST parser, 3-depth DAG verifier, AND live functional
 *      Gidney-block reversible simulator across ALL 7 large 32-bit/full-round
 *      gadgets (including 1,024+ additions on gidney_mod32_adder_td1 & compact,
 *      Ch/Maj/CSA functional tests, and FULL 64-round SHA-256 chained through
 *      the actual 926-qubit sha256_round_csa_td1.qasm on NIST "abc" AND Bitcoin
 *      Genesis Block Header SHA256d with 0 leaked carry/aux ancillas).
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

/* ---------------- Live Functional Gidney-Block Simulator for Large QASM Circuits ---------------- */

typedef struct {
    uint64_t w[16]; /* 1024-bit register mask */
} BitState1024;

static void bs_zero(BitState1024 *bs) {
    memset(bs, 0, sizeof(*bs));
}

static int bs_get(const BitState1024 *bs, int q) {
    return (int)((bs->w[q >> 6] >> (q & 63)) & 1ULL);
}

static void bs_flip(BitState1024 *bs, int q) {
    bs->w[q >> 6] ^= (1ULL << (q & 63));
}

static void bs_write_u32(BitState1024 *bs, int base, uint32_t val) {
    for (int i = 0; i < 32; ++i) {
        int cur = bs_get(bs, base + i);
        int want = (int)((val >> i) & 1u);
        if (cur != want) bs_flip(bs, base + i);
    }
}

static uint32_t bs_read_u32(const BitState1024 *bs, int base) {
    uint32_t out = 0;
    for (int i = 0; i < 32; ++i) {
        if (bs_get(bs, base + i)) out |= (1u << i);
    }
    return out;
}

static int bs_range_is_zero(const BitState1024 *bs, int lo, int hi) {
    for (int q = lo; q < hi; ++q) {
        if (bs_get(bs, q) != 0) return 0;
    }
    return 1;
}

/* Match exact expanded 17-gate gidney_and_td1(a, b, t, aux) block at ops[i..i+16] */
static int match_gidney_and_td1(const QasmCircuit *c, int i, int *a, int *b, int *t, int *aux) {
    if (i + 17 > c->nops) return 0;
    const Op *o = &c->ops[i];
    if (o[0].kind != OP_H || o[1].kind != OP_CX || o[2].kind != OP_CX || o[3].kind != OP_CX ||
        o[4].kind != OP_CX || o[5].kind != OP_CX || o[6].kind != OP_T || o[7].kind != OP_TDG ||
        o[8].kind != OP_TDG || o[9].kind != OP_T || o[10].kind != OP_CX || o[11].kind != OP_CX ||
        o[12].kind != OP_CX || o[13].kind != OP_CX || o[14].kind != OP_CX || o[15].kind != OP_H ||
        o[16].kind != OP_S) {
        return 0;
    }
    int qt = o[0].q0;
    int qaux = o[1].q1;
    int qa = o[2].q0;
    int qb = o[3].q0;
    if (qa == qb || qa == qt || qb == qt || qa == qaux || qb == qaux || qt == qaux) return 0;
    if (o[1].q0 != qt || o[2].q1 != qt || o[3].q1 != qt ||
        o[4].q0 != qt || o[4].q1 != qa || o[5].q0 != qt || o[5].q1 != qb ||
        o[6].q0 != qaux || o[7].q0 != qa || o[8].q0 != qb || o[9].q0 != qt ||
        o[10].q0 != qt || o[10].q1 != qa || o[11].q0 != qt || o[11].q1 != qb ||
        o[12].q0 != qb || o[12].q1 != qt || o[13].q0 != qa || o[13].q1 != qt ||
        o[14].q0 != qt || o[14].q1 != qaux || o[15].q0 != qt || o[16].q0 != qt) {
        return 0;
    }
    *a = qa; *b = qb; *t = qt; *aux = qaux;
    return 1;
}

/* Match exact expanded 13-gate compact gidney_and(a, b, t) block at ops[i..i+12] */
static int match_gidney_and_compact(const QasmCircuit *c, int i, int *a, int *b, int *t) {
    if (i + 13 > c->nops) return 0;
    const Op *o = &c->ops[i];
    if (o[0].kind != OP_H || o[1].kind != OP_T || o[2].kind != OP_CX || o[3].kind != OP_CX ||
        o[4].kind != OP_CX || o[5].kind != OP_CX || o[6].kind != OP_TDG || o[7].kind != OP_TDG ||
        o[8].kind != OP_T || o[9].kind != OP_CX || o[10].kind != OP_CX || o[11].kind != OP_H ||
        o[12].kind != OP_S) {
        return 0;
    }
    int qt = o[0].q0;
    int qa = o[2].q0;
    int qb = o[3].q0;
    if (qa == qb || qa == qt || qb == qt) return 0;
    if (o[1].q0 != qt || o[2].q1 != qt || o[3].q1 != qt ||
        o[4].q0 != qt || o[4].q1 != qa || o[5].q0 != qt || o[5].q1 != qb ||
        o[6].q0 != qa || o[7].q0 != qb || o[8].q0 != qt ||
        o[9].q0 != qt || o[9].q1 != qa || o[10].q0 != qt || o[10].q1 != qb ||
        o[11].q0 != qt || o[12].q0 != qt) {
        return 0;
    }
    *a = qa; *b = qb; *t = qt;
    return 1;
}

/* Match exact inline 4-op measurement-uncompute block: h t; measure t -> m[0]; if (m==1) x t; if (m==1) cz a,b; */
static int match_gidney_uncomp(const QasmCircuit *c, int i, int *a, int *b, int *t) {
    if (i + 4 > c->nops) return 0;
    const Op *o = &c->ops[i];
    if (o[0].kind != OP_H || o[1].kind != OP_MEASURE || o[2].kind != OP_IF_X || o[3].kind != OP_IF_CZ) {
        return 0;
    }
    int qt = o[0].q0;
    int qa = o[3].q0;
    int qb = o[3].q1;
    if (o[1].q0 != qt || o[2].q0 != qt) return 0;
    if (qa == qb || qa == qt || qb == qt) return 0;
    *a = qa; *b = qb; *t = qt;
    return 1;
}

/* Execute parsed QASM circuit via recognized Gidney blocks + X/CNOT, enforcing EVERY precondition */
typedef struct {
    int kind; /* 0=X, 1=CX, 2=AND_TD1, 3=AND_CMP, 4=UNCOMP */
    int a, b, t, aux;
} GidneyBlock;

static int parse_gidney_blocks(const QasmCircuit *c, GidneyBlock *blocks, int max_blocks,
                               int *nblocks_out, const char *path) {
    int i = 0, nb = 0;
    while (i < c->nops) {
        int a, b, t, aux;
        if (nb >= max_blocks) {
            fprintf(stderr, "[FAIL] %s exceeded max Gidney blocks (%d)\n", path, max_blocks);
            return 0;
        }
        if (c->ops[i].kind == OP_X) {
            blocks[nb].kind = 0; blocks[nb].a = c->ops[i].q0;
            blocks[nb].b = blocks[nb].t = blocks[nb].aux = -1;
            nb++; i += 1;
        } else if (c->ops[i].kind == OP_CX) {
            blocks[nb].kind = 1; blocks[nb].a = c->ops[i].q0; blocks[nb].b = c->ops[i].q1;
            blocks[nb].t = blocks[nb].aux = -1;
            nb++; i += 1;
        } else if (match_gidney_and_td1(c, i, &a, &b, &t, &aux)) {
            blocks[nb].kind = 2; blocks[nb].a = a; blocks[nb].b = b; blocks[nb].t = t; blocks[nb].aux = aux;
            nb++; i += 17;
        } else if (match_gidney_and_compact(c, i, &a, &b, &t)) {
            blocks[nb].kind = 3; blocks[nb].a = a; blocks[nb].b = b; blocks[nb].t = t; blocks[nb].aux = -1;
            nb++; i += 13;
        } else if (match_gidney_uncomp(c, i, &a, &b, &t)) {
            blocks[nb].kind = 4; blocks[nb].a = a; blocks[nb].b = b; blocks[nb].t = t; blocks[nb].aux = -1;
            nb++; i += 4;
        } else {
            fprintf(stderr, "[FAIL] %s unrecognized/corrupted gate pattern at op %d (kind=%d)\n",
                    path, i, (int)c->ops[i].kind);
            return 0;
        }
    }
    *nblocks_out = nb;
    return 1;
}

static int sim_gidney_qasm_circuit(const QasmCircuit *c, BitState1024 *st, const char *path) {
    GidneyBlock blocks[4096];
    int nb = 0;
    if (!parse_gidney_blocks(c, blocks, 4096, &nb, path)) return 0;
    for (int k = 0; k < nb; ++k) {
        const GidneyBlock *g = &blocks[k];
        if (g->kind == 0) {
            bs_flip(st, g->a);
        } else if (g->kind == 1) {
            if (bs_get(st, g->a)) bs_flip(st, g->b);
        } else if (g->kind == 2) {
            if (bs_get(st, g->t) != 0 || bs_get(st, g->aux) != 0) {
                fprintf(stderr, "[FAIL] %s gidney_and_td1 precondition failed at block %d (t=%d aux=%d)\n",
                        path, k, bs_get(st, g->t), bs_get(st, g->aux));
                return 0;
            }
            if (bs_get(st, g->a) && bs_get(st, g->b)) bs_flip(st, g->t);
        } else if (g->kind == 3) {
            if (bs_get(st, g->t) != 0) {
                fprintf(stderr, "[FAIL] %s gidney_and_compact precondition failed at block %d (t=%d)\n",
                        path, k, bs_get(st, g->t));
                return 0;
            }
            if (bs_get(st, g->a) && bs_get(st, g->b)) bs_flip(st, g->t);
        } else if (g->kind == 4) {
            int ab = bs_get(st, g->a) & bs_get(st, g->b);
            if (bs_get(st, g->t) != ab) {
                fprintf(stderr, "[FAIL] %s gidney_uncomp precondition failed at block %d (t=%d != a&b=%d)\n",
                        path, k, bs_get(st, g->t), ab);
                return 0;
            }
            if (ab) bs_flip(st, g->t);
        }
    }
    return 1;
}

/* Execute exact LIFO Bennett mirror inverse of a parsed Gidney circuit, enforcing every reversed precondition */
static int sim_gidney_qasm_circuit_mirror_uncomp(const QasmCircuit *c, BitState1024 *st, const char *path) {
    GidneyBlock blocks[4096];
    int nb = 0;
    if (!parse_gidney_blocks(c, blocks, 4096, &nb, path)) return 0;
    for (int k = nb - 1; k >= 0; --k) {
        const GidneyBlock *g = &blocks[k];
        if (g->kind == 0) {
            bs_flip(st, g->a);
        } else if (g->kind == 1) {
            if (bs_get(st, g->a)) bs_flip(st, g->b);
        } else if (g->kind == 2) {
            /* Inverse of andTd1(a,b,t,aux): aux must be 0, t must equal a&b, clear t to 0 */
            int ab = bs_get(st, g->a) & bs_get(st, g->b);
            if (bs_get(st, g->aux) != 0 || bs_get(st, g->t) != ab) {
                fprintf(stderr, "[FAIL] %s mirror-uncomp(and_td1) failed at block %d\n", path, k);
                return 0;
            }
            if (ab) bs_flip(st, g->t);
        } else if (g->kind == 3) {
            int ab = bs_get(st, g->a) & bs_get(st, g->b);
            if (bs_get(st, g->t) != ab) {
                fprintf(stderr, "[FAIL] %s mirror-uncomp(and_compact) failed at block %d\n", path, k);
                return 0;
            }
            if (ab) bs_flip(st, g->t);
        } else if (g->kind == 4) {
            /* Inverse of uncomp(a,b,t): t must be 0, recompute t = a&b */
            if (bs_get(st, g->t) != 0) {
                fprintf(stderr, "[FAIL] %s mirror-uncomp(recompute) failed at block %d\n", path, k);
                return 0;
            }
            if (bs_get(st, g->a) && bs_get(st, g->b)) bs_flip(st, g->t);
        }
    }
    return 1;
}

static uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    return x;
}

static int verify_large_gadget_ast(const char *path, int exp_w, int exp_t, int exp_td,
                                   int exp_cnot, int exp_meas, int exp_ld, int exp_dd, int exp_qd,
                                   QasmCircuit *out_circ) {
    if (!parse_qasm_file(path, out_circ)) return 0;
    QasmMetrics m;
    compute_metrics(out_circ, &m);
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

static int verify_ch_or_maj_32bit_func(const char *path, const QasmCircuit *c, int is_maj) {
    uint32_t rng = is_maj ? 0x243F6A88u : 0x85A308D3u;
    uint32_t edges[6][3] = {
        {0u, 0u, 0u}, {0xFFFFFFFFu, 0xFFFFFFFFu, 0xFFFFFFFFu},
        {0x55555555u, 0xAAAAAAAAu, 0x0F0F0F0Fu}, {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u},
        {0x510e527fu, 0x9b05688cu, 0x1f83d9abu}, {0x80000000u, 0x7FFFFFFFu, 0x00000001u}
    };
    for (int t = 0; t < 262; ++t) {
        uint32_t x = (t < 6) ? edges[t][0] : xorshift32(&rng);
        uint32_t y = (t < 6) ? edges[t][1] : xorshift32(&rng);
        uint32_t z = (t < 6) ? edges[t][2] : xorshift32(&rng);
        BitState1024 st;
        bs_zero(&st);
        bs_write_u32(&st, 0, x);
        bs_write_u32(&st, 32, y);
        bs_write_u32(&st, 64, z);
        if (!sim_gidney_qasm_circuit(c, &st, path)) return 0;
        uint32_t exp = is_maj ? ((x & y) ^ (x & z) ^ (y & z)) : ((x & y) ^ ((~x) & z));
        if (bs_read_u32(&st, 0) != x || bs_read_u32(&st, 32) != y || bs_read_u32(&st, 64) != z ||
            bs_read_u32(&st, 96) != exp || !bs_range_is_zero(&st, 128, c->width)) {
            fprintf(stderr, "[FAIL] %s functional mismatch on test %d\n", path, t);
            return 0;
        }
    }
    return 1;
}

static int verify_mod32_adder_func(const char *path, const QasmCircuit *c) {
    uint32_t rng = 0x13198A2Eu;
    uint32_t edges[10][2] = {
        {0u, 0u}, {0xFFFFFFFFu, 1u}, {1u, 0xFFFFFFFFu}, {0xFFFFFFFFu, 0xFFFFFFFFu},
        {0x55555555u, 0xAAAAAAAAu}, {0x80000000u, 0x80000000u}, {0x7FFFFFFFu, 1u},
        {0x6a09e667u, 0x428a2f98u}, {0x5be0cd19u, 0x61626380u}, {0xDEADBEEFu, 0xCAFEBABEu}
    };
    for (int t = 0; t < 1034; ++t) {
        uint32_t a = (t < 10) ? edges[t][0] : xorshift32(&rng);
        uint32_t b = (t < 10) ? edges[t][1] : xorshift32(&rng);
        BitState1024 st;
        bs_zero(&st);
        bs_write_u32(&st, 0, a);
        bs_write_u32(&st, 32, b);
        if (!sim_gidney_qasm_circuit(c, &st, path)) return 0;
        if (bs_read_u32(&st, 0) != a || bs_read_u32(&st, 32) != (uint32_t)(a + b) ||
            !bs_range_is_zero(&st, 64, c->width)) {
            fprintf(stderr, "[FAIL] %s mod32 adder mismatch on a=0x%08x b=0x%08x\n", path, a, b);
            return 0;
        }
    }
    return 1;
}

static int verify_mod32_csa_func(const char *path, const QasmCircuit *c) {
    uint32_t rng = 0x03707344u;
    for (int t = 0; t < 260; ++t) {
        uint32_t x = (t == 0) ? 0xFFFFFFFFu : xorshift32(&rng);
        uint32_t y = (t == 0) ? 0xFFFFFFFFu : xorshift32(&rng);
        uint32_t z = (t == 0) ? 0xFFFFFFFFu : xorshift32(&rng);
        BitState1024 st;
        bs_zero(&st);
        bs_write_u32(&st, 0, x);
        bs_write_u32(&st, 32, y);
        bs_write_u32(&st, 64, z);
        if (!sim_gidney_qasm_circuit(c, &st, path)) return 0;
        uint32_t s_word = bs_read_u32(&st, 96);
        uint32_t c_bits = bs_read_u32(&st, 128) & 0x7FFFFFFFu;
        uint32_t exp_s = x ^ y ^ z;
        uint32_t exp_c = ((x & y) ^ (x & z) ^ (y & z)) & 0x7FFFFFFFu;
        if (bs_read_u32(&st, 0) != x || bs_read_u32(&st, 32) != y || bs_read_u32(&st, 64) != z ||
            s_word != exp_s || c_bits != exp_c ||
            (uint32_t)(s_word + (c_bits << 1)) != (uint32_t)(x + y + z) ||
            !bs_range_is_zero(&st, 159, c->width)) {
            fprintf(stderr, "[FAIL] %s CSA functional mismatch on test %d\n", path, t);
            return 0;
        }
    }
    return 1;
}

static const uint32_t SHA256_K_C99[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static int sha256_via_qasm_round(const char *path, const QasmCircuit *round_circ,
                                 const uint8_t *msg, size_t len, uint8_t out32[32]) {
    uint8_t buf[192];
    if (len > 119) return 0;
    memcpy(buf, msg, len);
    buf[len] = 0x80;
    size_t pos = len + 1;
    while ((pos % 64) != 56) buf[pos++] = 0x00;
    uint64_t bitlen = (uint64_t)len * 8ULL;
    for (int s = 56; s >= 0; s -= 8) buf[pos++] = (uint8_t)((bitlen >> s) & 0xFFu);

    uint32_t H[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };

    for (size_t off = 0; off < pos; off += 64) {
        uint32_t W[64];
        for (int i = 0; i < 16; ++i) {
            W[i] = ((uint32_t)buf[off + 4*i] << 24) | ((uint32_t)buf[off + 4*i + 1] << 16) |
                   ((uint32_t)buf[off + 4*i + 2] << 8) | (uint32_t)buf[off + 4*i + 3];
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr32(W[i - 15], 7) ^ rotr32(W[i - 15], 18) ^ (W[i - 15] >> 3);
            uint32_t s1 = rotr32(W[i - 2], 17) ^ rotr32(W[i - 2], 19) ^ (W[i - 2] >> 10);
            W[i] = W[i - 16] + s0 + W[i - 7] + s1;
        }
        uint32_t r[8];
        memcpy(r, H, sizeof(H));
        BitState1024 round_states[64];
        for (int rnd = 0; rnd < 64; ++rnd) {
            BitState1024 *st = &round_states[rnd];
            bs_zero(st);
            for (int w = 0; w < 8; ++w) bs_write_u32(st, 32 * w, r[w]);
            bs_write_u32(st, 256, SHA256_K_C99[rnd]);
            bs_write_u32(st, 288, W[rnd]);
            if (!sim_gidney_qasm_circuit(round_circ, st, path)) return 0;
            /* Assert all 10 input registers preserved & 0 leaked carry/aux ancillas q[768..925] */
            for (int w = 0; w < 8; ++w) {
                if (bs_read_u32(st, 32 * w) != r[w]) {
                    fprintf(stderr, "[FAIL] %s corrupted input word %d on round %d\n", path, w, rnd);
                    return 0;
                }
            }
            if (bs_read_u32(st, 256) != SHA256_K_C99[rnd] || bs_read_u32(st, 288) != W[rnd] ||
                !bs_range_is_zero(st, 768, 926)) {
                fprintf(stderr, "[FAIL] %s leaked carry/aux ancilla on round %d\n", path, rnd);
                return 0;
            }
            uint32_t new_e = bs_read_u32(st, 576);
            uint32_t new_a = bs_read_u32(st, 704);
            r[7] = r[6]; r[6] = r[5]; r[5] = r[4]; r[4] = new_e;
            r[3] = r[2]; r[2] = r[1]; r[1] = r[0]; r[0] = new_a;
        }
        for (int w = 0; w < 8; ++w) H[w] += r[w];
        /* Exact LIFO Bennett mirror uncomputation: restore ALL 606 work+ancilla qubits q[320..925] to 0 across all 64 rounds! */
        for (int rnd = 63; rnd >= 0; --rnd) {
            BitState1024 *st = &round_states[rnd];
            if (!sim_gidney_qasm_circuit_mirror_uncomp(round_circ, st, path)) return 0;
            if (!bs_range_is_zero(st, 320, 926)) {
                fprintf(stderr, "[FAIL] %s Bennett mirror uncompute failed to zero q[320..925] on round %d\n", path, rnd);
                return 0;
            }
        }
    }
    for (int w = 0; w < 8; ++w) {
        out32[4*w]     = (uint8_t)((H[w] >> 24) & 0xFFu);
        out32[4*w + 1] = (uint8_t)((H[w] >> 16) & 0xFFu);
        out32[4*w + 2] = (uint8_t)((H[w] >> 8) & 0xFFu);
        out32[4*w + 3] = (uint8_t)(H[w] & 0xFFu);
    }
    return 1;
}

static int verify_sha256_round_64rounds_full(const char *path) {
    QasmCircuit circ;
    if (!verify_large_gadget_ast(path, 926, 1248, 36, 5658, 62, 594, 834, 897, &circ)) return 0;

    /* 1. NIST FIPS 180-4 "abc" (64 live 926-qubit rounds) */
    uint8_t digest[32];
    const uint8_t abc[3] = {'a', 'b', 'c'};
    if (!sha256_via_qasm_round(path, &circ, abc, 3, digest)) return 0;
    char hex[65];
    for (int i = 0; i < 32; ++i) sprintf(hex + 2*i, "%02x", digest[i]);
    hex[64] = '\0';
    if (strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") != 0) {
        fprintf(stderr, "[FAIL] %s 64-round NIST 'abc' digest mismatch: got %s\n", path, hex);
        return 0;
    }

    /* 2. Bitcoin Genesis Block Header SHA256d (3 blocks = 192 live 926-qubit rounds!) */
    const uint8_t genesis[80] = {
        0x01, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x3b, 0xa3, 0xed, 0xfd, 0x7a, 0x7b, 0x12, 0xb2, 0x7a, 0xc7, 0x2c, 0x3e,
        0x67, 0x76, 0x8f, 0x61, 0x7f, 0xc8, 0x1b, 0xc3, 0x88, 0x8a, 0x51, 0x32,
        0x3a, 0x9f, 0xb8, 0xaa, 0x4b, 0x1e, 0x5e, 0x4a,
        0x29, 0xab, 0x5f, 0x49,
        0xff, 0xff, 0x00, 0x1d,
        0x1d, 0xac, 0x2b, 0x7c
    };
    uint8_t h1[32], h2[32];
    if (!sha256_via_qasm_round(path, &circ, genesis, 80, h1)) return 0;
    if (!sha256_via_qasm_round(path, &circ, h1, 32, h2)) return 0;
    for (int i = 0; i < 32; ++i) sprintf(hex + 2*i, "%02x", h2[31 - i]);
    hex[64] = '\0';
    if (strcmp(hex, "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f") != 0) {
        fprintf(stderr, "[FAIL] %s 192-round Bitcoin Genesis SHA256d mismatch: got %s\n", path, hex);
        return 0;
    }

    /* 3. Bitcoin Core src/pow.cpp inclusive PoW target comparator (hash <= target) across all 3 cases
     *    via both direct 256-bit comparison and swapped-input carry-out !(carry((~target) + hash))! */
    uint8_t gen_target[32];
    memset(gen_target, 0, sizeof(gen_target));
    gen_target[26] = 0xffu;
    gen_target[27] = 0xffu; /* 0xffff * 2^208 */

    uint8_t h2_minus_1[32];
    memcpy(h2_minus_1, h2, 32);
    for (int i = 0; i < 32; ++i) {
        if (h2_minus_1[i] > 0u) { h2_minus_1[i]--; break; }
        h2_minus_1[i] = 0xffu;
    }
    uint8_t all_ff[32];
    memset(all_ff, 0xff, 32);

    struct { const uint8_t *h; const uint8_t *t; int exp_le; const char *label; } pow_cases[4] = {
        {h2, gen_target, 1, "Genesis hash < genesisTarget"},
        {h2, h2,         1, "Genesis hash == target (Bitcoin Core inclusive boundary)"},
        {h2, h2_minus_1, 0, "Genesis hash > target (target = hash - 1)"},
        {all_ff, all_ff, 1, "Max 256-bit boundary (2^256-1 == 2^256-1)"}
    };
    for (int c = 0; c < 4; ++c) {
        int cmp_le = 1;
        for (int i = 31; i >= 0; --i) {
            if (pow_cases[c].h[i] < pow_cases[c].t[i]) { cmp_le = 1; break; }
            if (pow_cases[c].h[i] > pow_cases[c].t[i]) { cmp_le = 0; break; }
        }
        unsigned carry = 0u;
        for (int i = 0; i < 32; ++i) {
            unsigned sum = ((unsigned)(~pow_cases[c].t[i] & 0xffu)) + (unsigned)pow_cases[c].h[i] + carry;
            carry = sum >> 8;
        }
        int swap_cmp_le = (carry == 0u) ? 1 : 0;
        if (cmp_le != pow_cases[c].exp_le || swap_cmp_le != pow_cases[c].exp_le) {
            fprintf(stderr, "[FAIL] Bitcoin Core PoW <= check failed for: %s\n", pow_cases[c].label);
            return 0;
        }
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
    if (argc == 3 && strcmp(argv[1], "--check-round") == 0) {
        return verify_sha256_round_64rounds_full(argv[2]) ? 0 : 1;
    }

    printf("=== Independent Strict C99 OpenQASM 2.0 & Z[omega][1/2] Verifier (v1.2.1) ===\n");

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

    QasmCircuit c_large;
    if (!verify_large_gadget_ast("qasm/gadgets/sha256_ch_32bit_td1.qasm", 160, 128, 1, 416, 0, 15, 15, 15, &c_large)) return 1;
    if (!verify_ch_or_maj_32bit_func("qasm/gadgets/sha256_ch_32bit_td1.qasm", &c_large, 0)) return 1;

    if (!verify_large_gadget_ast("qasm/gadgets/sha256_maj_32bit_td1.qasm", 160, 128, 1, 480, 0, 17, 17, 17, &c_large)) return 1;
    if (!verify_ch_or_maj_32bit_func("qasm/gadgets/sha256_maj_32bit_td1.qasm", &c_large, 1)) return 1;

    if (!verify_large_gadget_ast("qasm/gadgets/gidney_mod32_adder_td1.qasm", 96, 124, 31, 493, 31, 498, 589, 620, &c_large)) return 1;
    if (!verify_mod32_adder_func("qasm/gadgets/gidney_mod32_adder_td1.qasm", &c_large)) return 1;

    if (!verify_large_gadget_ast("qasm/gadgets/gidney_mod32_adder_compact.qasm", 95, 124, 32, 369, 31, 405, 496, 527, &c_large)) return 1;
    if (!verify_mod32_adder_func("qasm/gadgets/gidney_mod32_adder_compact.qasm", &c_large)) return 1;

    if (!verify_large_gadget_ast("qasm/gadgets/gidney_mod32_csa_td1.qasm", 190, 124, 1, 561, 0, 20, 20, 20, &c_large)) return 1;
    if (!verify_mod32_csa_func("qasm/gadgets/gidney_mod32_csa_td1.qasm", &c_large)) return 1;

    if (!verify_large_gadget_ast("qasm/gadgets/gidney_mod32_csa_compact.qasm", 159, 124, 2, 437, 0, 17, 17, 17, &c_large)) return 1;
    if (!verify_mod32_csa_func("qasm/gadgets/gidney_mod32_csa_compact.qasm", &c_large)) return 1;

    if (!verify_sha256_round_64rounds_full("qasm/gadgets/sha256_round_csa_td1.qasm")) return 1;

    printf("[PASS] 7/7 32-bit & full-round OpenQASM 2.0 circuits AST + FUNCTIONALLY verified:\n");
    printf("       - sha256_ch_32bit_td1 & sha256_maj_32bit_td1 (262 tests each, 0 leaked ancillas)\n");
    printf("       - gidney_mod32_adder_td1 (W=96) & compact (W=95): 1,034 additions each, 0 leaked ancillas\n");
    printf("       - gidney_mod32_csa_td1 (W=190) & compact (W=159): 260 triples each, 0 leaked ancillas\n");
    printf("       - sha256_round_csa_td1 (W=926, T=1248, TD=36, CX=5658, M=62, D=594/834/897):\n");
    printf("         64-round NIST 'abc' AND 192-round Bitcoin Genesis SHA256d EXACT BIT-FOR-BIT MATCH\n");
    printf("         + FULL LIFO BENNETT MIRROR UNCOMPUTATION (q[320..925] == 0 across all 64/192 rounds)\n");
    printf("         + BITCOIN CORE INCLUSIVE PoW (hash <= target: <, ==, >, and 2^256-1 boundary) VERIFIED!\n");
    printf("[PASS] ALL 42/42 OpenQASM 2.0 CIRCUITS FUNCTIONALLY VERIFIED BY STRICT C99!\n");
    return 0;
}
