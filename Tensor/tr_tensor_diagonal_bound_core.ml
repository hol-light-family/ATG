(* ------------------------------------------------------------------------- *)
(* Monomial comparison rules used by the slack bound procedure of            *)
(* Tensor/tr_tensor_diagonal_bound.ml (the tactic DIAG_BOUND_TAC).           *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - A grade (n,b,t,c) is a 4-tuple of numbers, denoting the monomial c T    *)
(*   pow t B b N pow n (a product) of a scale                                *)
(*   (tr_tensor_diagonal_bound_core_v s g).                                  *)
(* - tr_tensor_diagonal_bound_core_v is an ordinary definition. Never unfold *)
(*   it on concrete huge grades.                                             *)
(* - The test tr_tensor_diagonal_bound_core_dom is a predicate; on literals  *)
(*   it is decided by NUM_REDUCE_CONV after rewriting with                   *)
(*   tr_tensor_diagonal_horizon (5000 digit numbers, a small computation).   *)
(* - tr_tensor_diagonal_bound_core_r up x y is if up then x <= y else        *)
(*   y <= x.                                                                 *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 35 of the 38 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_scale.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_bound_core_dom = new_definition
 `tr_tensor_diagonal_bound_core_dom (n1:num,b1:num,t1:num,c1:num) (n2:num,b2:num,t2:num,c2:num) <=>
    c1 = 0 /\ 0 < c2 \/
    0 < c2 /\
    (n1 < n2 /\ b1 < tr_tensor_diagonal_horizon /\ t1 < tr_tensor_diagonal_horizon /\ c1 <= tr_tensor_diagonal_horizon \/
     n1 = n2 /\
     (b1 < b2 /\ t1 < tr_tensor_diagonal_horizon /\ c1 <= tr_tensor_diagonal_horizon \/
      b1 = b2 /\
      (t1 < t2 /\ c1 <= tr_tensor_diagonal_horizon \/
       t1 = t2 /\ c1 < c2)))`;;

let tr_tensor_diagonal_bound_core_v = new_definition
 `tr_tensor_diagonal_bound_core_v s (n:num,b:num,t:num,c:num) =
    c * tr_tensor_diagonal_scale_T s EXP t * tr_tensor_diagonal_scale_B s b * tr_tensor_diagonal_scale_N s EXP n`;;

let TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP = prove
 (`!x y z i j. x < z /\ 0 < y /\ i < j ==> x * z EXP i < y * z EXP j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC LTE_TRANS `z EXP (SUC i)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[EXP; LT_MULT_RCANCEL; EXP_EQ_0];
    TRANS_TAC LE_TRANS `z EXP j` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP_B = prove
 (`!s x y i j. x < tr_tensor_diagonal_scale_B s 1 /\ 0 < y /\ i < j
               ==> x * tr_tensor_diagonal_scale_B s i < y * tr_tensor_diagonal_scale_B s j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `y:num`; `tr_tensor_diagonal_scale_B s 1`; `i:num`; `j:num`]
         TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP) THEN
  ASM_REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_SCALE_B_MUL; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_AUX_T = prove
 (`!s t c. tr_tensor_diagonal_scale s /\ t < tr_tensor_diagonal_horizon /\ c <= tr_tensor_diagonal_horizon
           ==> c * tr_tensor_diagonal_scale_T s EXP t < tr_tensor_diagonal_scale_B s 1`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LT_TRANS `1 * tr_tensor_diagonal_scale_T s EXP tr_tensor_diagonal_scale_far s` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP; TR_TENSOR_DIAGONAL_SCALE_HORIZON_LT_T;
    TR_TENSOR_DIAGONAL_SCALE_FAR_LARGE; TR_TENSOR_DIAGONAL_SCALE_T_SMALL]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_AUX_N = prove
 (`!s b t c. tr_tensor_diagonal_scale s /\ b < tr_tensor_diagonal_horizon /\ t < tr_tensor_diagonal_horizon /\ c <= tr_tensor_diagonal_horizon
             ==> (c * tr_tensor_diagonal_scale_T s EXP t) * tr_tensor_diagonal_scale_B s b < tr_tensor_diagonal_scale_N s`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LT_TRANS `1 * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_scale_far s)` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP_B; TR_TENSOR_DIAGONAL_BOUND_CORE_AUX_T;
    TR_TENSOR_DIAGONAL_SCALE_FAR_LARGE; TR_TENSOR_DIAGONAL_SCALE_B_FAR_LT_N]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_LT_OF_DOM = prove
 (`!s a b. tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bound_core_dom a b
           ==> tr_tensor_diagonal_bound_core_v s a < tr_tensor_diagonal_bound_core_v s b`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_bound_core_dom; tr_tensor_diagonal_bound_core_v;
    MULT_ASSOC] THEN
  ASM_SMT_TAC[MULT_EQ_0; EXP_EQ_0; TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP;
    TR_TENSOR_DIAGONAL_BOUND_CORE_AUX_N; LT_MULT_RCANCEL; TR_TENSOR_DIAGONAL_BOUND_CORE_JUMP_B;
    TR_TENSOR_DIAGONAL_BOUND_CORE_AUX_T; TR_TENSOR_DIAGONAL_SCALE_HORIZON_LT_T;
    TR_TENSOR_DIAGONAL_SCALE_B_POS; TR_TENSOR_DIAGONAL_SCALE_N_POS]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_LIT = prove
 (`!s c. c = tr_tensor_diagonal_bound_core_v s (0,0,0,c)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; EXP; TR_TENSOR_DIAGONAL_SCALE_B_ZERO; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_T = prove
 (`!s. tr_tensor_diagonal_scale_T s = tr_tensor_diagonal_bound_core_v s (0,0,1,1)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; EXP; EXP_1; TR_TENSOR_DIAGONAL_SCALE_B_ZERO; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_B = prove
 (`!s b. tr_tensor_diagonal_scale_B s b = tr_tensor_diagonal_bound_core_v s (0,b,0,1)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; EXP; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_N = prove
 (`!s. tr_tensor_diagonal_scale_N s = tr_tensor_diagonal_bound_core_v s (1,0,0,1)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; EXP; EXP_1; TR_TENSOR_DIAGONAL_SCALE_B_ZERO; MULT_CLAUSES]);;

let tr_tensor_diagonal_bound_core_g_mul = new_definition
 `tr_tensor_diagonal_bound_core_g_mul (n1:num,b1:num,t1:num,c1:num) (n2:num,b2:num,t2:num,c2:num) =
    (n1 + n2, b1 + b2, t1 + t2, c1 * c2)`;;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_MUL = prove
 (`!s a b. tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_mul a b) =
           tr_tensor_diagonal_bound_core_v s a * tr_tensor_diagonal_bound_core_v s b`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_bound_core_g_mul; tr_tensor_diagonal_bound_core_v;
    TR_TENSOR_DIAGONAL_SCALE_B_ADD; EXP_ADD; MULT_AC]);;

let tr_tensor_diagonal_bound_core_g_pow = new_definition
 `tr_tensor_diagonal_bound_core_g_pow (n1:num,b1:num,t1:num,c1:num) k =
    (n1 * k, b1 * k, t1 * k, c1 EXP k)`;;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_POW = prove
 (`!s a k. tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_pow a k) =
           tr_tensor_diagonal_bound_core_v s a EXP k`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_bound_core_g_pow; tr_tensor_diagonal_bound_core_v;
              TR_TENSOR_DIAGONAL_SCALE_B_MUL; EXP_MULT; MULT_EXP]);;

let tr_tensor_diagonal_bound_core_g_coef = new_definition
 `tr_tensor_diagonal_bound_core_g_coef (n1:num,b1:num,t1:num,c1:num) (c:num) = (n1,b1,t1,c)`;;

let TR_TENSOR_DIAGONAL_BOUND_CORE_V_ADD = prove
 (`!s a p q. tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a (p + q)) =
             tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a p) +
             tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a q)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_bound_core_g_coef; tr_tensor_diagonal_bound_core_v;
              RIGHT_ADD_DISTRIB]);;

let tr_tensor_diagonal_bound_core_r = new_definition
 `tr_tensor_diagonal_bound_core_r up (x:num) y <=> if up then x <= y else y <= x`;;

let TR_TENSOR_DIAGONAL_BOUND_CORE_R_OF_EQ = prove
 (`!up x y. x = y ==> tr_tensor_diagonal_bound_core_r up x y`,
  REWRITE_TAC[FORALL_BOOL_THM; tr_tensor_diagonal_bound_core_r] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_R_TRANS = prove
 (`!up x y z. tr_tensor_diagonal_bound_core_r up x y /\ tr_tensor_diagonal_bound_core_r up y z
             ==> tr_tensor_diagonal_bound_core_r up x z`,
  REWRITE_TAC[FORALL_BOOL_THM; tr_tensor_diagonal_bound_core_r] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_R_MUL = prove
 (`!s up x y a b.
     tr_tensor_diagonal_bound_core_r up x (tr_tensor_diagonal_bound_core_v s a) /\
     tr_tensor_diagonal_bound_core_r up y (tr_tensor_diagonal_bound_core_v s b)
     ==> tr_tensor_diagonal_bound_core_r up (x * y) (tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_mul a b))`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_V_MUL; FORALL_BOOL_THM;
    tr_tensor_diagonal_bound_core_r] THEN MESON_TAC[LE_MULT2]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_R_POW = prove
 (`!s up x k a.
     tr_tensor_diagonal_bound_core_r up x (tr_tensor_diagonal_bound_core_v s a)
     ==> tr_tensor_diagonal_bound_core_r up (x EXP k)
           (tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_pow a k))`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_V_POW; FORALL_BOOL_THM; tr_tensor_diagonal_bound_core_r;
    EXP_MONO_LE]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_R_ADD = prove
 (`!s up x y a p q.
     tr_tensor_diagonal_bound_core_r up x (tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a p)) /\
     tr_tensor_diagonal_bound_core_r up y (tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a q))
     ==> tr_tensor_diagonal_bound_core_r up (x + y)
           (tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a (p + q)))`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_V_ADD; FORALL_BOOL_THM;
    tr_tensor_diagonal_bound_core_r] THEN MESON_TAC[LE_ADD2]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_R_TWO = prove
 (`!up x y. tr_tensor_diagonal_bound_core_r up x y ==> tr_tensor_diagonal_bound_core_r up (2 EXP x) (2 EXP y)`,
  REWRITE_TAC[FORALL_BOOL_THM; tr_tensor_diagonal_bound_core_r; LE_EXP; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_MUL = prove
 (`!s up x y a p q.
     tr_tensor_diagonal_bound_core_r up x (2 EXP tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a p)) /\
     tr_tensor_diagonal_bound_core_r up y (2 EXP tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a q))
     ==> tr_tensor_diagonal_bound_core_r up (x * y)
           (2 EXP tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_coef a (p + q)))`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_V_ADD; EXP_ADD; FORALL_BOOL_THM;
    tr_tensor_diagonal_bound_core_r] THEN MESON_TAC[LE_MULT2]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_POW = prove
 (`!s up x y a b.
     tr_tensor_diagonal_bound_core_r up x (2 EXP tr_tensor_diagonal_bound_core_v s a) /\
     tr_tensor_diagonal_bound_core_r up y (tr_tensor_diagonal_bound_core_v s b)
     ==> tr_tensor_diagonal_bound_core_r up (x EXP y)
           (2 EXP tr_tensor_diagonal_bound_core_v s (tr_tensor_diagonal_bound_core_g_mul a b))`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_V_MUL; EXP_MULT; FORALL_BOOL_THM;
    tr_tensor_diagonal_bound_core_r] THEN
  GEN_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [TRANS_TAC LE_TRANS `(2 EXP tr_tensor_diagonal_bound_core_v s a) EXP y` THEN
    ASM_SIMP_TAC[EXP_MONO_LE; LE_EXP; EXP_EQ_0; ARITH_EQ];
    SUBGOAL_THEN `~(x = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[EXP_EQ_0];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS `x EXP tr_tensor_diagonal_bound_core_v s b` THEN
    ASM_SIMP_TAC[EXP_MONO_LE; LE_EXP]]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_ADD = prove
 (`!x y p. x <= 2 EXP p /\ y <= 2 EXP p ==> x + y <= 2 EXP (p + 1)`,
  REWRITE_TAC[EXP_ADD; EXP_1] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_N = prove
 (`!s. tr_tensor_diagonal_scale_N s = 2 EXP tr_tensor_diagonal_bound_core_v s (0,1000000,0,1)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; EXP; MULT_CLAUSES; tr_tensor_diagonal_scale_N; tr_tensor_diagonal_scale_L]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_B = prove
 (`!s b. tr_tensor_diagonal_scale_B s b = 2 EXP tr_tensor_diagonal_bound_core_v s (0,0,1,b)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; EXP; EXP_1; MULT_CLAUSES;
    tr_tensor_diagonal_scale_B]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_T = prove
 (`!s. tr_tensor_diagonal_scale_T s <= 2 EXP tr_tensor_diagonal_bound_core_v s (0,0,1,1)`,
  SIMP_TAC[tr_tensor_diagonal_bound_core_v; EXP; EXP_1; MULT_CLAUSES;
    TR_TENSOR_DIAGONAL_SCALE_B_ZERO; LT_POW2_REFL; LT_IMP_LE]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_T_LO = prove
 (`!s. tr_tensor_diagonal_scale s ==> 2 EXP tr_tensor_diagonal_bound_core_v s (0,0,0,0) <= tr_tensor_diagonal_scale_T s`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SCALE_T_POS) THEN
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; MULT_CLAUSES; EXP] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_LIT_LO = prove
 (`!s x z. 2 EXP z <= x ==> 2 EXP tr_tensor_diagonal_bound_core_v s (0,0,0,z) <= x`,
  REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_BOUND_CORE_V_LIT]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_LIT_HI = prove
 (`!s x z. x <= 2 EXP z ==> x <= 2 EXP tr_tensor_diagonal_bound_core_v s (0,0,0,z)`,
  REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_BOUND_CORE_V_LIT]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_L_LIT_HI_PRIME = prove
 (`!s x. x <= 2 EXP tr_tensor_diagonal_bound_core_v s (0,0,0,x)`,
  REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_BOUND_CORE_V_LIT] THEN SIMP_TAC[LT_POW2_REFL; LT_IMP_LE]);;

let TR_TENSOR_DIAGONAL_BOUND_CORE_TWO_LT = prove
 (`!a b. a < b ==> 2 EXP a < 2 EXP b`,
  REWRITE_TAC[LT_EXP] THEN ARITH_TAC);;
