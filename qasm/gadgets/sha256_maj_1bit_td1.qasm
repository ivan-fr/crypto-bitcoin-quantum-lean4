OPENQASM 2.0;
include "qelib1.inc";
gate gidney_and_td1 a,b,t,aux { h t; cx t,aux; cx a,t; cx b,t; cx t,a; cx t,b; t aux; tdg a; tdg b; t t; cx t,a; cx t,b; cx b,t; cx a,t; cx t,aux; h t; s t; }
qreg q[5];
cx q[0],q[1];
cx q[0],q[2];
gidney_and_td1 q[1],q[2],q[3],q[4];
cx q[0],q[3];
cx q[0],q[2];
cx q[0],q[1];
