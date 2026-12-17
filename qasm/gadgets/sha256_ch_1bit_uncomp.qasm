OPENQASM 2.0;
include "qelib1.inc";
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[5];
creg m[1];
cx q[2],q[1];
gidney_and_td1 q[0],q[1],q[3],q[4];
cx q[2],q[1];
cx q[2],q[3];
cx q[2],q[3];
cx q[2],q[1];
h q[3];
measure q[3] -> m[0];
if (m == 1) x q[3];
if (m == 1) cz q[0],q[1];
cx q[2],q[1];
