(* ========================================================================= *)
(* Evaluation for the two natural substitutions of the counting argument:    *)
(* the pullback abc_count_pull p s r c by a 2 x 2 matrix of Witt vectors and *)
(* the substitution abc_count_pow_x p s r e of an e-th power for the first   *)
(* variable.                                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_statement.ml and ABC/abc_witt_eval.ml. An    *)
(*   algebra over r is a ring homomorphism h:A->B from r to a; a Witt vector *)
(*   over r is taken to a by composition with h; a vector of two Witt        *)
(*   vectors over a is x:num->num->B with x i in the carrier of              *)
(*   abc_witt_w p s a for i < 2; a 2 x 2 matrix c of Witt vectors has its    *)
(*   entries c a b (a, b < 2) in the carrier of abc_witt_w p s r; the matrix *)
(*   operations are those of Library/rmatrix.ml over the index set of the    *)
(*   i < 2 (rmatrix_map, rmatrix_apply, rmatrix_mul), as in                  *)
(*   ABC/abc_count_statement.ml.                                             *)
(* - Statements using the Witt ring assume prime p /\ ~(p = 2) (see          *)
(*   ABC/abc_witt_vec.ml).                                                   *)
(* - abc_count_pull p s r c and abc_count_pow_x p s r e map                  *)
(*   poly_ring r (abc_count_slot s) into itself (ABC_COUNT_PULL_SLOT,        *)
(*   ABC_COUNT_POW_X_SLOT) and are ring homomorphisms of the slot ring       *)
(*   fixing the constants (ABC_COUNT_PULL_HOMOMORPHISM, ABC_COUNT_PULL_C,    *)
(*   ABC_COUNT_POW_X_HOMOMORPHISM, ABC_COUNT_POW_X_C).                       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_count_statement.ml";;
needs "ABC/abc_witt_eval.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Slot polynomials and their Witt vectors (auxiliary lemmas).               *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_PULL_CORESTRICT = prove
 (`!(R:B ring) (r:A ring) (t:V->bool) u g.
        ring_homomorphism(R,poly_ring r t) g /\
        (!x. x IN ring_carrier R ==> g x IN ring_carrier(poly_ring r u))
        ==> ring_homomorphism(R,poly_ring r u) g`,
  ASM_SIMP_TAC[RING_HOMOMORPHISM; POLY_RING; SUBSET; FORALL_IN_IMAGE]);;

let ABC_COUNT_PULL_W_INCL = prove
 (`!p s (r:A ring) (t:V->bool) u.
        prime p /\ ~(p = 2) /\ t SUBSET u
        ==> ring_homomorphism(abc_witt_w p s (poly_ring r t),
                              abc_witt_w p s (poly_ring r u)) (\x. x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (t:V->bool)`;
                 `poly_ring (r:A ring) (u:V->bool)`;
                   `I:((V->num)->A)->((V->num)->A)`]
    ABC_WITT_W_MAP) THEN
  ASM_SIMP_TAC[POLY_RING_HOMOMORPHISM_I; I_O_ID]);;

let ABC_COUNT_PULL_W_INCL_SUM = prove
 (`!p s (r:A ring) (t:V->bool) u (k:K->bool) (g:K->num->(V->num)->A).
        prime p /\ ~(p = 2) /\ t SUBSET u /\ FINITE k /\
        (!i. i IN k ==> g i IN ring_carrier(abc_witt_w p s (poly_ring r t)))
        ==> ring_sum (abc_witt_w p s (poly_ring r u)) k g =
            ring_sum (abc_witt_w p s (poly_ring r t)) k g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_PULL_W_INCL) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUM; o_DEF; ETA_AX]);;

let ABC_COUNT_PULL_W_INCL_MUL = prove
 (`!p s (r:A ring) (t:V->bool) u x y.
        prime p /\ ~(p = 2) /\ t SUBSET u /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r t)) /\
        y IN ring_carrier(abc_witt_w p s (poly_ring r t))
        ==> ring_mul (abc_witt_w p s (poly_ring r u)) x y =
            ring_mul (abc_witt_w p s (poly_ring r t)) x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_PULL_W_INCL) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]);;

let ABC_COUNT_PULL_W_INCL_POW = prove
 (`!p s (r:A ring) (t:V->bool) u x n.
        prime p /\ ~(p = 2) /\ t SUBSET u /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r t))
        ==> ring_pow (abc_witt_w p s (poly_ring r u)) x n =
            ring_pow (abc_witt_w p s (poly_ring r t)) x n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_PULL_W_INCL) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW]);;

let ABC_COUNT_PULL_IN_SLOT = prove
 (`!s i j. (i,j) IN abc_count_slot s <=> i < 2 /\ j < s`,
  REWRITE_TAC[abc_count_slot; IN_ELIM_THM]);;

let ABC_COUNT_PULL_POLY_0 = prove
 (`!(r:A ring) (t:V->bool). poly_0 r IN ring_carrier(poly_ring r t)`,
  REWRITE_TAC[GSYM POLY_CONST_0; POLY_CONST; RING_0]);;

let ABC_COUNT_PULL_GEN_SLOT = prove
 (`!(r:A ring) s (y:num->num->(num#num->num)->A) f.
        (!i j. i < 2 /\ j < s
               ==> y i j IN ring_carrier(poly_ring r (abc_count_slot s))) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r) y f IN
            ring_carrier(poly_ring r (abc_count_slot s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_waeval] THEN
  SUBGOAL_THEN
   `poly_extend (r,poly_ring r (:num#num)) (poly_const r)
      (\v. (y:num->num->(num#num->num)->A) (FST v) (SND v)) f =
    poly_extend (r,poly_ring r (:num#num)) (poly_const r)
      (\v. if v IN abc_count_slot s then y (FST v) (SND v) else poly_0 r) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN ASM_SMT_TAC[ABC_COUNT_PULL_IN_SLOT;
      POLY_RING_MONO];
    ASM_SMT_TAC[POLY_EXTEND_IN_SUBRING; POLY_RING_SUBRING_OF_POLY_RING;
      POLY_CONST; POLY_MONOMIAL_IN_CARRIER; ABC_COUNT_PULL_IN_SLOT;
        ABC_COUNT_PULL_POLY_0]]);;

let ABC_COUNT_PULL_GEN_HOM = prove
 (`!(r:A ring) s (y:num->num->(num#num->num)->A).
        (!i j. i < 2 /\ j < s
               ==> y i j IN ring_carrier(poly_ring r (abc_count_slot s)))
        ==> ring_homomorphism (poly_ring r (abc_count_slot s),
                               poly_ring r (abc_count_slot s))
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r) y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COUNT_PULL_CORESTRICT THEN
  EXISTS_TAC `(:num#num)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r) y =
      poly_extend (r,poly_ring r (:num#num)) (poly_const r)
        (\v. (y:num->num->(num#num->num)->A) (FST v) (SND v))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; abc_witt_waeval]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; FORALL_PAIR_THM;
                ABC_COUNT_PULL_IN_SLOT] THEN
    ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV];
    ASM_SIMP_TAC[ABC_COUNT_PULL_GEN_SLOT]]);;

let ABC_COUNT_PULL_CONST_W = prove
 (`!p s (r:A ring) (t:V->bool) (x:num->A).
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> (poly_const r o x) IN ring_carrier(abc_witt_w p s (poly_ring r
          t))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; o_THM; POLY_CONST; POLY_CONST_0;
      POLY_RING]);;

let ABC_COUNT_PULL_WX_W = prove
 (`!p s (r:A ring) i.
        prime p /\ ~(p = 2) /\ i < 2
        ==> abc_witt_wx r s i IN
            ring_carrier(abc_witt_w p s (poly_ring r (abc_count_slot s)))`,
  ASM_SIMP_TAC[ABC_WITT_W_CARRIER; abc_witt_wx] THEN
  ASM_SMT_TAC[ABC_COUNT_PULL_POLY_0; POLY_VAR;
    ABC_COUNT_PULL_IN_SLOT; POLY_RING]);;

let ABC_COUNT_PULL_VEC_W = prove
 (`!p s (r:A ring) c i.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        i < 2
        ==> rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
              {i | i < 2} {i | i < 2}
              (rmatrix_map (\x:num->A. poly_const r o x)
                           {i | i < 2} {i | i < 2} c)
              (abc_witt_wx r s) i IN
            ring_carrier(abc_witt_w p s (poly_ring r (abc_count_slot s)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_sum (abc_witt_w p s (poly_ring r (:num#num))) {j | j < 2}
      (\j. ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
             (rmatrix_map (\x:num->A. poly_const r o x)
                          {i | i < 2} {i | i < 2} c i j)
             (abc_witt_wx r s j)) =
    ring_sum (abc_witt_w p s (poly_ring r (abc_count_slot s))) {j | j < 2}
      (\j. ring_mul (abc_witt_w p s (poly_ring r (abc_count_slot s)))
             (poly_const r o c i j) (abc_witt_wx r s j))`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[RING_SUM]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (abc_witt_w p s (poly_ring r (:num#num))) {j | j < 2}
      (\j. ring_mul (abc_witt_w p s (poly_ring r (abc_count_slot s)))
             (poly_const r o (c:num->num->num->A) i j) (abc_witt_wx r s
               j))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_MAP_COMPONENT;
     ABC_COUNT_PULL_W_INCL_MUL; ABC_COUNT_PULL_CONST_W;
     ABC_COUNT_PULL_WX_W];
    MATCH_MP_TAC ABC_COUNT_PULL_W_INCL_SUM THEN
    ASM_SIMP_TAC[SUBSET_UNIV; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
                 ABC_COUNT_PULL_CONST_W; ABC_COUNT_PULL_WX_W]]);;

let ABC_COUNT_POW_X_VEC_W = prove
 (`!p s (r:A ring) e i.
        prime p /\ ~(p = 2)
        ==> abc_count_vec2
              (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
                        (abc_witt_wx r s 0) e)
              (abc_witt_wx r s 1) i IN
            ring_carrier(abc_witt_w p s (poly_ring r (abc_count_slot s)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_count_vec2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `abc_count_slot s`;
                   `(:num#num)`; `abc_witt_wx (r:A ring) s 0`; `e:num`]
      ABC_COUNT_PULL_W_INCL_POW) THEN
    ASM_SIMP_TAC[SUBSET_UNIV; ABC_COUNT_PULL_WX_W; ARITH_RULE `0 < 2`;
                 RING_POW];
    ASM_SIMP_TAC[ABC_COUNT_PULL_WX_W; ARITH_RULE `1 < 2`]]);;

let ABC_COUNT_PULL_ALT = prove
 (`!p s (r:A ring) c.
        abc_count_pull p s r c =
        abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
          (rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
             {i | i < 2} {i | i < 2}
             (rmatrix_map (\x:num->A. poly_const r o x)
                          {i | i < 2} {i | i < 2} c)
             (abc_witt_wx r s))`,
  REWRITE_TAC[FUN_EQ_THM; abc_count_pull]);;

let ABC_COUNT_POW_X_ALT = prove
 (`!p s (r:A ring) e.
        abc_count_pow_x p s r e =
        abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
          (abc_count_vec2
             (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
                       (abc_witt_wx r s 0) e)
             (abc_witt_wx r s 1))`,
  REWRITE_TAC[FUN_EQ_THM; abc_count_pow_x]);;

(* ------------------------------------------------------------------------- *)
(* The two substitutions are algebra homomorphisms of the slot ring.         *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_PULL_HOMOMORPHISM = prove
 (`!p s (r:A ring) c.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r))
        ==> ring_homomorphism (poly_ring r (abc_count_slot s),
                               poly_ring r (abc_count_slot s))
                              (abc_count_pull p s r c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_PULL_ALT] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_GEN_HOM THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_PULL_VEC_W]);;

let ABC_COUNT_PULL_C = prove
 (`!p s (r:A ring) c a.
        a IN ring_carrier r
        ==> abc_count_pull p s r c (poly_const r a) = poly_const r a`,
  ASM_SMT_TAC[abc_count_pull; ABC_WITT_WAEVAL_C;
      RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_COUNT_PULL_SLOT = prove
 (`!p s (r:A ring) c f.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_count_pull p s r c f IN
            ring_carrier(poly_ring r (abc_count_slot s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_PULL_ALT] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_GEN_SLOT THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_PULL_VEC_W]);;

let ABC_COUNT_POW_X_HOMOMORPHISM = prove
 (`!p s (r:A ring) e.
        prime p /\ ~(p = 2)
        ==> ring_homomorphism (poly_ring r (abc_count_slot s),
                               poly_ring r (abc_count_slot s))
                              (abc_count_pow_x p s r e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_POW_X_ALT] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_GEN_HOM THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_POW_X_VEC_W]);;

let ABC_COUNT_POW_X_C = prove
 (`!p s (r:A ring) e a.
        a IN ring_carrier r
        ==> abc_count_pow_x p s r e (poly_const r a) = poly_const r a`,
  ASM_SMT_TAC[abc_count_pow_x; ABC_WITT_WAEVAL_C;
      RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_COUNT_POW_X_SLOT = prove
 (`!p s (r:A ring) e f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_count_pow_x p s r e f IN
            ring_carrier(poly_ring r (abc_count_slot s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_POW_X_ALT] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_GEN_SLOT THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_POW_X_VEC_W]);;

(* ------------------------------------------------------------------------- *)
(* Composition of evaluations (auxiliary lemmas).                            *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_PULL_SLOT_EQ = prove
 (`!(r:A ring) (a:B ring) h (x:num->num->B) y s f.
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        (!i j. i < 2 /\ j < s ==> x i j IN ring_carrier a) /\
        (!i j. i < 2 /\ j < s ==> x i j = y i j)
        ==> abc_witt_waeval (r,a) h x f = abc_witt_waeval (r,a) h y f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_waeval] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN ASM_SMT_TAC[ABC_COUNT_PULL_IN_SLOT]);;

let ABC_COUNT_PULL_WAEVAL_HOM = prove
 (`!(r:A ring) (a:B ring) h (x:num->num->B).
        ring_homomorphism(r,a) h /\ (!i j. x i j IN ring_carrier a)
        ==> ring_homomorphism(poly_ring r (:num#num),a)
                             (abc_witt_waeval (r,a) h x)`,
  MATCH_ACCEPT_TAC ABC_WITT_RING_HOMOMORPHISM_WAEVAL);;

let ABC_COUNT_PULL_GEN_EVAL = prove
 (`!(r:A ring) (a:B ring) h (x:num->num->B)
    (y:num->num->(num#num->num)->A) f.
        ring_homomorphism(r,a) h /\
        (!i j. x i j IN ring_carrier a) /\
        (!i j. y i j IN ring_carrier(poly_ring r (:num#num))) /\
        ring_polynomial r f
        ==> abc_witt_waeval (r,a) h x
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r) y f) =
            abc_witt_waeval (r,a) h (\i. abc_witt_waeval (r,a) h x o y i) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:num#num)`; `a:B ring`;
                 `poly_const r:A->(num#num->num)->A`;
                 `abc_witt_waeval (r:A ring,a:B ring) (h:A->B)
                    (x:num->num->B)`;
                 `y:num->num->(num#num->num)->A`; `f:(num#num->num)->A`]
    ABC_WITT_ALG_HOM_WAEVAL) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_COUNT_PULL_WAEVAL_HOM;
    abc_witt_waeval; POLY_EXTEND_EQ; o_THM; IN_POLY_RING_CARRIER; POLY_EXTEND;
    ABC_WITT_WAEVAL_C]);;

let ABC_COUNT_PULL_WX_W2 = prove
 (`!p s (r:A ring) i.
        prime p /\ ~(p = 2)
        ==> abc_witt_wx r s i IN
            ring_carrier(abc_witt_w p s (poly_ring r (:num#num)))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_wx; ABC_COUNT_PULL_POLY_0; POLY_VAR;
    POLY_RING]);;

let ABC_COUNT_PULL_WITT_COMP = prove
 (`!p s (r:A ring) (a:B ring) h g (x:num->num->B) c i.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        ring_homomorphism(poly_ring r (:num#num),a) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
        (!j. j < 2 ==> g o abc_witt_wx r s j = x j) /\
        (!i j. i < 2 /\ j < 2 ==> c i j IN ring_carrier(abc_witt_w p s r)) /\
        i < 2
        ==> g o rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                  {i | i < 2} {i | i < 2}
                  (rmatrix_map (\x:num->A. poly_const r o x)
                               {i | i < 2} {i | i < 2} c)
                  (abc_witt_wx r s) i =
            rmatrix_apply (abc_witt_w p s a) {i | i < 2} {i | i < 2}
              (rmatrix_map (\y:num->A. h o y) {i | i < 2} {i | i < 2} c) x i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                 `a:B ring`; `g:((num#num->num)->A)->B`] ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\j. ring_mul (abc_witt_w p s (poly_ring r (:num#num)))
           (rmatrix_map (\x:num->A. poly_const r o x)
                        {i | i < 2} {i | i < 2} c i j)
           (abc_witt_wx r s j)`; `{j:num | j < 2}`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
      RMATRIX_MAP_COMPONENT; ABC_COUNT_PULL_CONST_W; ABC_COUNT_PULL_WX_W2];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; o_THM; RMATRIX_MAP_COMPONENT;
    RING_HOMOMORPHISM_MUL; ABC_COUNT_PULL_CONST_W; ABC_COUNT_PULL_WX_W2;
    ABC_WITT_W_ALG_HOM_MAP_C; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_COUNT_PULL_GEN_WAEVAL = prove
 (`!p s (r:A ring) (a:B ring) h (x:num->num->B)
    (Y:num->num->(num#num->num)->A) (z:num->num->B) f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. i < 2 ==> x i IN ring_carrier(abc_witt_w p s a)) /\
        (!i. i < 2
             ==> Y i IN
                 ring_carrier(abc_witt_w p s (poly_ring r (abc_count_slot
                   s)))) /\
        (!i j. i < 2 /\ j < s ==> z i j IN ring_carrier a) /\
        (!g. ring_homomorphism(poly_ring r (:num#num),a) g /\
             (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
             (!j. j < 2 ==> g o abc_witt_wx r s j = x j)
             ==> !i. i < 2 ==> g o Y i = z i) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_witt_waeval (r,a) h x
              (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r) Y f) =
            abc_witt_waeval (r,a) h z f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `x' = \i. if i < 2 then (x:num->num->B) i else (\j:num. ring_0 a)` THEN
  ABBREV_TAC
   `Y' = \i. if i < 2 then (Y:num->num->(num#num->num)->A) i
             else (\j:num. poly_0 r)` THEN
  SUBGOAL_THEN
   `(!i j. (x':num->num->B) i j IN ring_carrier a) /\
    (!i. i < 2 ==> x' i = x i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j. (Y':num->num->(num#num->num)->A) i j IN
           ring_carrier(poly_ring r (:num#num))) /\
    (!i j. i < 2 ==> Y' i j IN ring_carrier(poly_ring r (abc_count_slot s))) /\
    (!i. i < 2 ==> Y' i = Y i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y'" THEN ASM_SMT_TAC[ABC_COUNT_PULL_POLY_0; POLY_RING_MONO;
     SUBSET_UNIV; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_waeval (r:A ring,poly_ring r (:num#num)) (poly_const r)
      (Y':num->num->(num#num->num)->A) f IN
    ring_carrier(poly_ring r (abc_count_slot s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_COUNT_PULL_GEN_SLOT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `abc_witt_waeval (r:A ring,a:B ring) (h:A->B) (x':num->num->B)
      (abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
         (Y':num->num->(num#num->num)->A) f)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_COUNT_PULL_SLOT_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_COUNT_PULL_GEN_EVAL; IN_POLY_RING_CARRIER;
    ABC_COUNT_PULL_WAEVAL_HOM; ABC_WITT_WAEVAL_C; ABC_WITT_MAP_WAEVAL_WX;
    ABC_COUNT_PULL_SLOT_EQ]);;

let ABC_COUNT_PULL_APPLY_ASSOC = prove
 (`!(R:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b v i.
        FINITE t /\ FINITE u /\
        (!i k. i IN s /\ k IN t ==> a i k IN ring_carrier R) /\
        (!k j. k IN t /\ j IN u ==> b k j IN ring_carrier R) /\
        (!j. j IN u ==> v j IN ring_carrier R) /\ i IN s
        ==> rmatrix_apply R s t a (rmatrix_apply R t u b v) i =
            rmatrix_apply R s u (rmatrix_mul R s t u a b) v i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum R t (\k:L. ring_sum R u
      (\j:M. ring_mul R ((a:K->L->A) i k)
                        (ring_mul R ((b:L->M->A) k j) ((v:M->A) j))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_APPLY_COMPONENT; RING_SUM_LMUL; RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RMATRIX_MUL_COMPONENT; RING_SUM_RMUL;
    RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of a pullback and of a power substitution.                     *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_WAEVAL_PULL = prove
 (`!p s (r:A ring) (a:B ring) h (x:num->num->B) c f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. i < 2 ==> x i IN ring_carrier(abc_witt_w p s a)) /\
        (!i j. i < 2 /\ j < 2 ==> c i j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_witt_waeval (r,a) h x (abc_count_pull p s r c f) =
            abc_witt_waeval (r,a) h
              (rmatrix_apply (abc_witt_w p s a) {i | i < 2} {i | i < 2}
                 (rmatrix_map (\y:num->A. h o y) {i | i < 2} {i | i < 2} c)
                 x) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_PULL_ALT] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_GEN_WAEVAL THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_PULL_VEC_W] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_SUM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COUNT_PULL_WITT_COMP THEN
    ASM_REWRITE_TAC[]]);;

let ABC_COUNT_WAEVAL_POW_X = prove
 (`!p s (r:A ring) (a:B ring) h (x:num->num->B) e f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. i < 2 ==> x i IN ring_carrier(abc_witt_w p s a)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_witt_waeval (r,a) h x (abc_count_pow_x p s r e f) =
            abc_witt_waeval (r,a) h
              (abc_count_vec2 (ring_pow (abc_witt_w p s a) (x 0) e) (x 1)) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_POW_X_ALT] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_GEN_WAEVAL THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_POW_X_VEC_W] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_POW; ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[abc_count_vec2] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:num#num)`;
                 `a:B ring`; `g:((num#num->num)->A)->B`] ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; ABC_COUNT_PULL_WX_W2]);;

let ABC_COUNT_POW_X_ONE = prove
 (`!p s (r:A ring) f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_count_pow_x p s r 1 f = f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_count_pow_x; RING_POW_1;
    ABC_COUNT_PULL_WX_W2] THEN
  TRANS_TAC EQ_TRANS
   `abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
      (abc_witt_wx r s) (f:(num#num->num)->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COUNT_PULL_SLOT_EQ THEN EXISTS_TAC `s:num` THEN
    ASM_REWRITE_TAC[abc_count_vec2] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
      ASM_SIMP_TAC[ABC_COUNT_PULL_WX_W2];
      MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
      ASM_SIMP_TAC[ABC_COUNT_PULL_WX_W2];
      ASM_SMT_TAC[]];
    MATCH_MP_TAC ABC_WITT_WAEVAL_WX THEN
    ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET]]);;
