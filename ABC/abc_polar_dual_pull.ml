(* ========================================================================= *)
(* Linear maps on Witt variables: the encoding of a tuple by an integer      *)
(* matrix (x |-> (sum over j of A i j x j)_i), the pullback of scalar        *)
(* polynomials along the encoding of the Witt variables, and the change of   *)
(* variables formula for invariant derivatives (Taylor coefficients) under   *)
(* pullback; pullback preserves weighted homogeneity and degree bounds.      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The Witt vectors abc_witt_w (ABC/abc_witt_vec.ml), the scalar           *)
(*   polynomials abc_witt_wp, abc_witt_waeval, abc_witt_wx,                  *)
(*   abc_witt_inv_deriv (ABC/abc_witt_defs.ml), abc_witt_inv_support         *)
(*   (ABC/abc_witt_translate.ml), abc_witt_homog and abc_witt_deg            *)
(*   (ABC/abc_witt_weight.ml) are as defined there.                          *)
(* - The encoding by the integer matrix A is                                 *)
(*   abc_polar_encode r JJ A x = \i. ring_sum r JJ (\j. ring_mul r           *)
(*   (ring_of_int r (A i j)) (x j)) for a ring r and the finite column set   *)
(*   JJ; its additivity is ABC_POLAR_ENCODE_ADD.                             *)
(* - The pullback is abc_polar_pull k p s JJ A, abc_witt_waeval at the       *)
(*   encoded Witt variables (abc_witt_wx k s) in                             *)
(*   abc_witt_w p s (poly_ring k (:B#num)); its statements are for f IN      *)
(*   ring_carrier(abc_witt_wp k s) (abc_witt_wp is over the whole type A).   *)
(* - The Witt ring statements assume prime p /\ ~(p = 2)                     *)
(*   (ABC/abc_witt_vec.ml); tuples of Witt vectors have values in the        *)
(*   carrier on JJ.                                                          *)
(* - That abc_polar_pull is an algebra map into the polynomials on           *)
(*   JJ CROSS (h < s) is ABC_POLAR_PULL_IN and ABC_POLAR_PULL_HOMOMORPHISM.  *)
(*   ABC_POLAR_HOMOG_ENCODE: the encoded Witt variables are homogeneous of   *)
(*   weight 1 (abc_witt_w_homog).                                            *)
(* - Lemmas: ABC_POLAR_ENCODE_IN (encodings lie in the ring),                *)
(*   ABC_POLAR_ENCODE_ZERO, ABC_POLAR_ENCODE_W_SUBSET and                    *)
(*   ABC_POLAR_ENCODE_WX_SLOT (the encoded Witt variables are polynomials    *)
(*   on JJ CROSS (h < s)), ABC_POLAR_PULL_EQ (abc_polar_pull as a function   *)
(*   abc_witt_waeval), ABC_POLAR_PULL_SUM, ABC_POLAR_PULL_MONOMIAL (the      *)
(*   pullback of c X^n), ABC_POLAR_PULL_INV_SUPPORT_MONOMIAL (the            *)
(*   multi-indices of abc_witt_inv_support are finite and on the slots       *)
(*   h < s), ABC_POLAR_PULL_RING_SUM_SUBSET (sums in poly rings on nested    *)
(*   variable sets), ABC_POLAR_PULL_POLY_CODOMAIN,                           *)
(*   ABC_POLAR_PULL_MONOMIAL_SMUL; for ABC_POLAR_INV_DERIV_PULL the nested   *)
(*   evaluation lemmas ABC_POLAR_PULL_INV_DERIV_NESTED,                      *)
(*   ABC_POLAR_PULL_WAEVAL_WX_OUTER, ABC_POLAR_PULL_WAEVAL_WX_INNER,         *)
(*   ABC_POLAR_PULL_COEFF_MAP_C_MUL_C.                                       *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_bounds.ml";;
needs "ABC/abc_witt_translate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Encoding by an integer matrix.                                            *)
(* ------------------------------------------------------------------------- *)

let abc_polar_encode = new_definition
 `abc_polar_encode (r:R ring) (JJ:B->bool) (A:A->B->int) (x:B->R) =
        \i. ring_sum r JJ (\j. ring_mul r (ring_of_int r (A i j)) (x j))`;;

let ABC_POLAR_ENCODE_APPLY = prove
 (`!(r:R ring) (JJ:B->bool) (A:A->B->int) x i.
        abc_polar_encode r JJ A x i =
        ring_sum r JJ (\j. ring_mul r (ring_of_int r (A i j)) (x j))`,
  REWRITE_TAC[abc_polar_encode]);;

let ABC_POLAR_ENCODE_ADD = prove
 (`!(r:R ring) (JJ:B->bool) (A:A->B->int) x y.
        FINITE JJ /\ (!j. j IN JJ ==> x j IN ring_carrier r /\
                                      y j IN ring_carrier r)
        ==> abc_polar_encode r JJ A (\j. ring_add r (x j) (y j)) =
            \i. ring_add r (abc_polar_encode r JJ A x i)
                           (abc_polar_encode r JJ A y i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_encode; FUN_EQ_THM] THEN
  ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; RING_OF_INT; RING_SUM_EQ; RING_ADD_LDISTRIB]);;

let ABC_POLAR_MAP_ENCODE = prove
 (`!(r:R ring) (r':S ring) (JJ:B->bool) (A:A->B->int) (g:R->S) x i.
        ring_homomorphism(r,r') g /\ FINITE JJ /\
        (!j. j IN JJ ==> x j IN ring_carrier r)
        ==> g (abc_polar_encode r JJ A x i) =
            abc_polar_encode r' JJ A (\j. g (x j)) i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_encode] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
                                     RING_MUL; RING_OF_INT]) THEN
  ASM_SMT_TAC[RING_SUM_EQ; o_THM; RING_OF_INT; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Pullback by the encoding.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_ENCODE_IN = prove
 (`!(r:R ring) (JJ:B->bool) (A:A->B->int) x i.
        abc_polar_encode r JJ A x i IN ring_carrier r`,
  REWRITE_TAC[abc_polar_encode; RING_SUM]);;

let ABC_POLAR_PULL_WX_IN_CROSS = prove
 (`!p s (k:K ring) (JJ:B->bool) j.
        prime p /\ ~(p = 2) /\ j IN JJ
        ==> abc_witt_wx k s j IN
            ring_carrier(abc_witt_w p s (poly_ring k (JJ CROSS {h | h < s})))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_wx; POLY_VAR; IN_CROSS; RING_0; POLY_RING_CLAUSES]);;

let ABC_POLAR_ENCODE_W_SUBSET = prove
 (`!p s (k:K ring) (S:V->bool) TT (JJ:B->bool) (A:A->B->int) x i.
        prime p /\ ~(p = 2) /\ S SUBSET TT /\ FINITE JJ /\
        (!j. j IN JJ ==> x j IN ring_carrier(abc_witt_w p s (poly_ring k S)))
        ==> abc_polar_encode (abc_witt_w p s (poly_ring k TT)) JJ A x i =
            abc_polar_encode (abc_witt_w p s (poly_ring k S)) JJ A x i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_witt_w p s (poly_ring (k:K ring) (S:V->bool))`;
                 `abc_witt_w p s (poly_ring (k:K ring) (TT:V->bool))`;
                 `JJ:B->bool`; `A:A->B->int`;
                 `\v:num->(V->num)->K. I o v`; `x:B->num->(V->num)->K`; `i:A`]
         ABC_POLAR_MAP_ENCODE) THEN
  ASM_SIMP_TAC[ABC_WITT_W_MAP; POLY_RING_HOMOMORPHISM_I; I_O_ID; ETA_AX]);;

let ABC_POLAR_ENCODE_WX_SLOT = prove
 (`!p s (k:K ring) (JJ:B->bool) (A:A->B->int) i n.
        prime p /\ ~(p = 2) /\ FINITE JJ
        ==> abc_polar_encode (abc_witt_w p s (poly_ring k (:B#num))) JJ A
                             (abc_witt_wx k s) i n IN
            ring_carrier(poly_ring k (JJ CROSS {h | h < s}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`;
                 `(JJ:B->bool) CROSS {h:num | h < s}`; `(:B#num)`;
                 `JJ:B->bool`; `A:A->B->int`; `abc_witt_wx (k:K ring) s:B->num->(B#num->num)->K`;
                 `i:A`] ABC_POLAR_ENCODE_W_SUBSET) THEN
  ASM_SIMP_TAC[SUBSET_UNIV; ABC_POLAR_PULL_WX_IN_CROSS] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_REWRITE_TAC[ABC_POLAR_ENCODE_IN]);;

let abc_polar_pull = new_definition
 `abc_polar_pull (k:K ring) (p:num) (s:num) (JJ:B->bool) (A:A->B->int)
                 (f:(A#num->num)->K) =
        abc_witt_waeval (k,poly_ring k (:B#num)) (poly_const k)
          (abc_polar_encode (abc_witt_w p s (poly_ring k (:B#num))) JJ A
                            (abc_witt_wx k s))
          f`;;

let ABC_POLAR_PULL_EQ = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int).
        abc_polar_pull k p s JJ A =
        abc_witt_waeval (k,poly_ring k (:B#num)) (poly_const k)
          (abc_polar_encode (abc_witt_w p s (poly_ring k (:B#num))) JJ A
                            (abc_witt_wx k s))`,
  REWRITE_TAC[FUN_EQ_THM; abc_polar_pull]);;

let ABC_POLAR_PULL_IN = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) f.
        prime p /\ ~(p = 2) /\ FINITE JJ /\
        f IN ring_carrier(abc_witt_wp k s)
        ==> abc_polar_pull k p s JJ A f IN
            ring_carrier(poly_ring k (JJ CROSS {h | h < s}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_pull; abc_witt_waeval] THEN
  MATCH_MP_TAC POLY_EXTEND_IN_SUBRING THEN
  ASM_SIMP_TAC[POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV;
               ABC_POLAR_ENCODE_WX_SLOT] THEN
  X_GEN_TAC `m:A#num->num` THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_CONST;
              POLY_VARS_CONST; EMPTY_SUBSET] THEN
  UNDISCH_TAC `f IN ring_carrier(abc_witt_wp (k:K ring) s:
                  ((A#num->num)->K)ring)` THEN
  SIMP_TAC[abc_witt_wp; RING_CARRIER_POLY_RING; IN_ELIM_THM]);;

let ABC_POLAR_PULL_POLY_CODOMAIN = prove
 (`!(r:A ring) (k:K ring) (S:V->bool) TT f.
        ring_homomorphism(r,poly_ring k TT) f /\
        (!x. x IN ring_carrier r ==> f x IN ring_carrier(poly_ring k S))
        ==> ring_homomorphism(r,poly_ring k S) f`,
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; POLY_RING_CLAUSES]);;

let ABC_POLAR_PULL_HOMOMORPHISM = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int).
        prime p /\ ~(p = 2) /\ FINITE JJ
        ==> ring_homomorphism
              ((abc_witt_wp k s:((A#num->num)->K)ring),
               poly_ring k (JJ CROSS {h | h < s}))
              (abc_polar_pull k p s JJ A) /\
            !c. c IN ring_carrier k
                ==> abc_polar_pull k p s JJ A (poly_const k c) =
                    poly_const k c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_PULL_POLY_CODOMAIN THEN
    EXISTS_TAC `(:B#num)` THEN ASM_SIMP_TAC[ABC_POLAR_PULL_IN; abc_witt_wp] THEN
    MATCH_MP_TAC ABC_WITT_HOM_RESTRICT_POLY THEN
    EXISTS_TAC `(:A#num)` THEN REWRITE_TAC[SUBSET_UNIV; ABC_POLAR_PULL_EQ] THEN
    MATCH_MP_TAC ABC_WITT_RING_HOMOMORPHISM_WAEVAL THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_W_SLOT_IN_CARRIER; ABC_POLAR_ENCODE_IN];
    ASM_SMT_TAC[abc_polar_pull; ABC_WITT_WAEVAL_C; RING_HOMOMORPHISM_POLY_CONST]]);;

let ABC_POLAR_WAEVAL_PULL = prove
 (`!(k:K ring) (l:L ring) (h:K->L) p s (JJ:B->bool) (A:A->B->int)
    (x:B->num->L) f.
        prime p /\ ~(p = 2) /\ FINITE JJ /\ ring_homomorphism(k,l) h /\
        (!j. j IN JJ ==> x j IN ring_carrier(abc_witt_w p s l)) /\
        f IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_waeval (k,l) h x (abc_polar_pull k p s JJ A f) =
            abc_witt_waeval (k,l) h
              (abc_polar_encode (abc_witt_w p s l) JJ A x) f`,
  (REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = \j:B. if j IN JJ then (x:B->num->L) j
                        else ring_0(abc_witt_w p s (l:L ring))` THEN
  SUBGOAL_THEN `!j:B. (y:B->num->L) j IN ring_carrier(abc_witt_w p s (l:L ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0]; ALL_TAC]) THEN
  (SUBGOAL_THEN `abc_polar_encode (abc_witt_w p s (l:L ring)) (JJ:B->bool) (A:A->B->int) (x:B->num->L) =
                abc_polar_encode (abc_witt_w p s l) JJ A y` SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_polar_encode; FUN_EQ_THM; RING_SUM_EQ]; ALL_TAC]) THEN
  (SUBGOAL_THEN `abc_witt_waeval (k,l) (h:K->L) (x:B->num->L) (abc_polar_pull k p s JJ (A:A->B->int) f) =
                abc_witt_waeval (k,l) h y (abc_polar_pull k p s JJ A f)` SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_EQ; ABC_POLAR_PULL_IN; IN_CROSS;
      ABC_WITT_W_SLOT_IN_CARRIER]; ALL_TAC]) THEN
  (REWRITE_TAC[ABC_POLAR_PULL_EQ] THEN
  MP_TAC(ISPECL [`k:K ring`; `poly_ring (k:K ring) (:B#num)`; `l:L ring`;
                 `poly_const (k:K ring):K->(B#num->num)->K`;
                 `abc_witt_waeval (k:K ring,l:L ring) (h:K->L) (y:B->num->L)`;
                 `abc_polar_encode (abc_witt_w p s (poly_ring (k:K ring) (:B#num))) (JJ:B->bool) (A:A->B->int)
                            (abc_witt_wx k s)`;
                 `f:(A#num->num)->K`] ABC_WITT_ALG_HOM_WAEVAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WP_RING_POLYNOMIAL;
     ABC_WITT_RING_HOMOMORPHISM_WAEVAL; ABC_WITT_W_SLOT_IN_CARRIER; ABC_POLAR_ENCODE_IN];
    DISCH_THEN SUBST1_TAC]) THEN
  (SUBGOAL_THEN
   `(\i. abc_witt_waeval (k,l) (h:K->L) (y:B->num->L) o
         abc_polar_encode (abc_witt_w p s (poly_ring k (:B#num))) (JJ:B->bool) (A:A->B->int)
         (abc_witt_wx k s) i) =
    abc_polar_encode (abc_witt_w p s l) JJ A y`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:A` THEN BETA_TAC THEN
    MP_TAC(ISPECL [`abc_witt_w p s (poly_ring (k:K ring) (:B#num))`;
                   `abc_witt_w p s (l:L ring)`; `JJ:B->bool`; `A:A->B->int`;
                   `\v:num->(B#num->num)->K. abc_witt_waeval (k,l) (h:K->L) (y:B->num->L) o v`;
                   `abc_witt_wx (k:K ring) s:B->num->(B#num->num)->K`; `i:A`]
           ABC_POLAR_MAP_ENCODE) THEN
    ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER] THEN ANTS_TAC THENL
     [MATCH_MP_TAC ABC_WITT_W_MAP THEN ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL;
        ABC_WITT_W_SLOT_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[ABC_WITT_MAP_WAEVAL_WX];
    ALL_TAC]) THEN
  (REWRITE_TAC[abc_witt_waeval] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `{v:A#num | SND v < s}` THEN
  ASM_REWRITE_TAC[GSYM abc_witt_wp; o_THM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_POLAR_ENCODE_IN];
    ASM_SMT_TAC[ABC_WITT_WAEVAL_C]]));;

let ABC_POLAR_ENCODE_ZERO = prove
 (`!(r:R ring) (JJ:B->bool) (A:A->B->int).
        abc_polar_encode r JJ A (\j. ring_0 r) = \i. ring_0 r`,
  ASM_SIMP_TAC[abc_polar_encode; RING_MUL_RZERO; RING_OF_INT; RING_SUM_0]);;

let ABC_POLAR_CONSTANT_COEFF_PULL = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) f.
        prime p /\ ~(p = 2) /\ FINITE JJ /\
        f IN ring_carrier(abc_witt_wp k s)
        ==> abc_polar_pull k p s JJ A f monomial_1 = f monomial_1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `k:K ring`; `\x:K. x`;
                 `abc_polar_pull (k:K ring) p s (JJ:B->bool) (A:A->B->int) f`]
         ABC_WITT_WAEVAL_ZERO) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ID; ABC_POLAR_PULL_IN; POLY_RING_IMP_POLYNOMIAL;
    ABC_POLAR_WAEVAL_PULL; RING_0; ABC_POLAR_ENCODE_ZERO; ABC_WITT_WAEVAL_ZERO;
    ABC_WITT_WP_RING_POLYNOMIAL]);;

let ABC_POLAR_PULL_INV_DERIV_NESTED = prove
 (`!p s (k:K ring) m (g:(B#num->num)->K).
        prime p /\ ~(p = 2) /\ g IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_inv_deriv p s k m g =
            abc_witt_waeval (k,poly_ring (poly_ring k (:B#num)) (:B#num))
              (poly_const (poly_ring k (:B#num)) o poly_const k)
              (\i. ring_add (abc_witt_w p s
                               (poly_ring (poly_ring k (:B#num)) (:B#num)))
                     (abc_witt_wx (poly_ring k (:B#num)) s i)
                     (poly_const (poly_ring k (:B#num)) o abc_witt_wx k s i))
              g m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `poly_ring (k:K ring) (:B#num)`;
                 `poly_const (k:K ring):K->(B#num->num)->K`;
                 `abc_witt_wx (k:K ring) s:B->num->(B#num->num)->K`;
                 `m:B#num->num`; `g:(B#num->num)->K`]
         ABC_WITT_WAEVAL_INV_DERIV_GEN) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WX_IN_CARRIER;
               ABC_WITT_INV_DERIV_WP; ABC_WITT_WAEVAL_WX] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_ADD_SYM; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER]);;

let ABC_POLAR_PULL_WAEVAL_WX_OUTER = prove
 (`!p s (k:K ring) (g:(B#num->num)->K).
        prime p /\ ~(p = 2) /\ g IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_waeval (k,poly_ring (poly_ring k (:B#num)) (:B#num))
              (poly_const (poly_ring k (:B#num)) o poly_const k)
              (abc_witt_wx (poly_ring k (:B#num)) s) g =
            poly_const k o g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `poly_ring (k:K ring) (:B#num)`;
                 `poly_const (k:K ring):K->(B#num->num)->K`;
                 `abc_witt_wx (k:K ring) s:B->num->(B#num->num)->K`;
                 `g:(B#num->num)->K`] ABC_WITT_MAP_WAEVAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WP_RING_POLYNOMIAL;
               ABC_WITT_WAEVAL_WX;
               MATCH_MP (ISPECL [`k:K ring`; `poly_ring (k:K ring) (:B#num)`;
                                 `poly_const (k:K ring):K->(B#num->num)->K`;
                                 `s:num`] ABC_WITT_MAP_MAP_WX)
                        (ISPECL [`k:K ring`; `(:B#num)`]
                                RING_HOMOMORPHISM_POLY_CONST)] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER];
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_COMPOSE_COEFFS; RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_POLAR_PULL_WAEVAL_WX_INNER = prove
 (`!p s (k:K ring) (g:(B#num->num)->K).
        prime p /\ ~(p = 2) /\ g IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_waeval (k,poly_ring (poly_ring k (:B#num)) (:B#num))
              (poly_const (poly_ring k (:B#num)) o poly_const k)
              (\i. poly_const (poly_ring k (:B#num)) o abc_witt_wx k s i) g =
            poly_const (poly_ring k (:B#num)) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `poly_ring (k:K ring) (:B#num)`;
                 `poly_ring (poly_ring (k:K ring) (:B#num)) (:B#num)`;
                 `poly_const (k:K ring):K->(B#num->num)->K`;
                 `poly_const (poly_ring (k:K ring) (:B#num)):
                   ((B#num->num)->K)->(B#num->num)->(B#num->num)->K`;
                 `abc_witt_wx (k:K ring) s:B->num->(B#num->num)->K`;
                 `g:(B#num->num)->K`] ABC_WITT_ALG_HOM_WAEVAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WP_RING_POLYNOMIAL;
               ABC_WITT_WAEVAL_WX] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

let ABC_POLAR_PULL_INV_SUPPORT_MONOMIAL = prove
 (`!p s (k:K ring) (f:(A#num->num)->K) n.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp k s) /\
        n IN abc_witt_inv_support p s k f
        ==> FINITE(monomial_vars n) /\ monomial_vars n SUBSET {v | SND v < s}`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[ABC_WITT_MEM_INV_SUPPORT_IFF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]) THEN
  REWRITE_TAC[poly_0; poly_const; COND_ID; NOT_FORALL_THM;
              ABC_WITT_COEFF_INV_DERIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A#num->num`) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `f:(A#num->num)->K`]
         ABC_WITT_COADD_VARS) THEN
  ASM_REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `tr_sum_elim (n:A#num->num) (m:A#num->num)` o
             CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{v:A#num | INL v IN {u:(A#num)+(A#num) |
                                    ~(tr_sum_elim (n:A#num->num) m u = 0)}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[injectivity "sum"];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; tr_sum_elim]];
    ASM_SMT_TAC[tr_sum_elim]]));;

let ABC_POLAR_PULL_MONOMIAL_SMUL = prove
 (`!(k:K ring) (n:V->num) c.
        c IN ring_carrier k /\ FINITE(monomial_vars n)
        ==> tr_mv_polynomial_monomial k n c =
            poly_mul k (poly_const k c)
                       (tr_mv_polynomial_monomial k n (ring_1 k))`,
  ASM_SMT_TAC[POLY_MUL_CONST; RING_POLYNOMIAL;
    TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1; FUN_EQ_THM;
    tr_mv_polynomial_monomial; RING_MUL_RID; RING_MUL_RZERO]);;

let ABC_POLAR_PULL_RING_SUM_SUBSET = prove
 (`!(k:K ring) (S:V->bool) TT (N:I->bool) g.
        S SUBSET TT /\ FINITE N /\
        (!n. n IN N ==> g n IN ring_carrier(poly_ring k S))
        ==> ring_sum (poly_ring k S) N g = ring_sum (poly_ring k TT) N g`,
  ASM_SMT_TAC[FUN_EQ_THM; TR_MV_POLYNOMIAL_COEFF_SUM_APPLY; POLY_RING_MONO]);;

let ABC_POLAR_PULL_MONOMIAL = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) n c.
        prime p /\ ~(p = 2) /\ FINITE JJ /\ c IN ring_carrier k /\
        FINITE(monomial_vars n) /\ monomial_vars n SUBSET {v | SND v < s}
        ==> abc_polar_pull k p s JJ A (tr_mv_polynomial_monomial k n c) =
            poly_mul k (poly_const k c)
              (abc_polar_pull k p s JJ A
                 (tr_mv_polynomial_monomial k n (ring_1 k)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_PULL_MONOMIAL_SMUL] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_PULL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL)
                             ASSUME_TAC) THEN
  REWRITE_TAC[abc_witt_wp] THEN REWRITE_TAC(tl(CONJUNCTS POLY_RING_CLAUSES)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; POLY_CONST; RING_1;
                                    TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING]));;

let ABC_POLAR_PULL_COEFF_MAP_C_MUL_C = prove
 (`!(k:K ring) s (P:(B#num->num)->K) Q (m:B#num->num).
        P IN ring_carrier(abc_witt_wp k s) /\
        Q IN ring_carrier(poly_ring k (:B#num))
        ==> poly_mul (poly_ring k (:B#num)) (poly_const k o P)
                     (poly_const (poly_ring k (:B#num)) Q) m =
            poly_mul k (poly_const k (P m)) Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(poly_const (k:K ring):K->(B#num->num)->K) o (P:(B#num->num)->K) IN
                ring_carrier(poly_ring (poly_ring k (:B#num)) (:B#num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_RING_MONO THEN ASM_SMT_TAC[abc_witt_wp; ABC_WITT_MAP_WP;
      RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:(B#num->num)->K) m IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(P:(B#num->num)->K) IN ring_carrier(abc_witt_wp k s)` THEN
    ASM_SIMP_TAC[abc_witt_wp; RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (poly_ring (k:K ring) (:B#num)) (:B#num)`;
                 `(poly_const (k:K ring):K->(B#num->num)->K) o (P:(B#num->num)->K)`;
                 `(poly_const (poly_ring (k:K ring) (:B#num)) (Q:(B#num->num)->K)):
                    (B#num->num)->(B#num->num)->K`]
         RING_MUL_SYM) THEN
  REWRITE_TAC(tl(CONJUNCTS POLY_RING_CLAUSES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; o_THM] THEN
  ASM_SMT_TAC[RING_MUL_SYM; POLY_RING_CLAUSES; POLY_CONST]);;

let ABC_POLAR_PULL_SUM = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) (N:I->bool) g.
        prime p /\ ~(p = 2) /\ FINITE JJ /\ FINITE N /\
        (!i. i IN N ==> g i IN ring_carrier(abc_witt_wp k s))
        ==> abc_polar_pull k p s JJ A (ring_sum (abc_witt_wp k s) N g) =
            ring_sum (poly_ring k (:B#num)) N
                     (\i. abc_polar_pull k p s JJ A (g i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_PULL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INST_TYPE [`:I`,`:K`] RING_HOMOMORPHISM_SUM) o
             CONJUNCT1) THEN
  ASM_SMT_TAC[o_DEF; ABC_POLAR_PULL_RING_SUM_SUBSET; ABC_POLAR_PULL_IN]);;

let ABC_POLAR_PULL_HOM_CC = prove
 (`!(k:K ring) (U:V->bool) (U':W->bool).
        ring_homomorphism(k,poly_ring (poly_ring k U) U')
                         (poly_const (poly_ring k U) o poly_const k)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_POLAR_PULL_NESTED_CARRIERS = prove
 (`!p s (k:K ring).
        prime p /\ ~(p = 2)
        ==> (!i:B. abc_witt_wx (poly_ring k (:B#num)) s i IN
                   ring_carrier(abc_witt_w p s
                                  (poly_ring (poly_ring k (:B#num)) (:B#num)))) /\
            (!i:B. poly_const (poly_ring k (:B#num)) o abc_witt_wx k s i IN
                   ring_carrier(abc_witt_w p s
                                  (poly_ring (poly_ring k (:B#num)) (:B#num))))`,
  SIMP_TAC[ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER]);;

let ABC_POLAR_INV_DERIV_PULL = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) m f.
        prime p /\ ~(p = 2) /\ FINITE JJ /\
        f IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_inv_deriv p s k m (abc_polar_pull k p s JJ A f) =
            abc_polar_pull k p s JJ A
              (ring_sum (abc_witt_wp k s) (abc_witt_inv_support p s k f)
                 (\n. tr_mv_polynomial_monomial k n
                        (abc_polar_pull k p s JJ A
                           (abc_witt_inv_deriv p s k n f) m)))`,
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(abc_witt_inv_support p s (k:K ring) (f:(A#num->num)->K))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_WITT_FINITE_INV_SUPPORT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN abc_witt_inv_support p s (k:K ring) (f:(A#num->num)->K)
        ==> FINITE(monomial_vars n) /\ monomial_vars n SUBSET {v:A#num | SND v < s}`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_POLAR_PULL_INV_SUPPORT_MONOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(abc_witt_wp (k:K ring) s)
        ==> abc_polar_pull k p s (JJ:B->bool) (A:A->B->int) g IN
            ring_carrier(abc_witt_wp k s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_wp] THEN
    MATCH_MP_TAC POLY_RING_MONO THEN
    EXISTS_TAC `(JJ:B->bool) CROSS {h:num | h < s}` THEN
    ASM_SMT_TAC[ABC_POLAR_PULL_IN; IN_CROSS];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `m:B#num->num`;
                 `abc_polar_pull (k:K ring) p s (JJ:B->bool) (A:A->B->int) f`]
         ABC_POLAR_PULL_INV_DERIV_NESTED) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[ABC_POLAR_WAEVAL_PULL; ABC_POLAR_PULL_HOM_CC; RING_ADD;
    ABC_POLAR_PULL_NESTED_CARRIERS; ABC_POLAR_ENCODE_ADD] THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_ADD; ABC_POLAR_PULL_HOM_CC;
               ABC_POLAR_ENCODE_IN] THEN
  (ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_SUM_APPLY; RING_MUL;
                ABC_WITT_WAEVAL_IN_CARRIER]) THEN
  (W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_PULL_SUM o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[abc_witt_wp; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; POLY_MONOMIAL_IN_CARRIER;
     ABC_WITT_INV_DERIV_WP];
    DISCH_THEN SUBST1_TAC]) THEN
  (MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:A#num->num` THEN DISCH_TAC THEN
  BETA_TAC) THEN
  (SUBGOAL_THEN `tr_mv_polynomial_monomial (k:K ring) (n:A#num->num) (ring_1 k) IN
                ring_carrier(abc_witt_wp k s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_witt_wp; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ETA_AX; GSYM ABC_POLAR_WAEVAL_PULL; ABC_POLAR_PULL_HOM_CC;
    ABC_POLAR_PULL_NESTED_CARRIERS; ABC_WITT_INV_DERIV_WP]) THEN
  (ASM_SIMP_TAC[ABC_POLAR_PULL_WAEVAL_WX_OUTER; ABC_POLAR_PULL_WAEVAL_WX_INNER;
               ABC_WITT_INV_DERIV_WP] THEN
  REWRITE_TAC(tl(CONJUNCTS POLY_RING_CLAUSES))) THEN
  (W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_PULL_COEFF_MAP_C_MUL_C o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_INV_DERIV_WP] THEN
    MATCH_MP_TAC POLY_RING_MONO THEN
    EXISTS_TAC `(JJ:B->bool) CROSS {h:num | h < s}` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; ABC_POLAR_PULL_IN];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_POLAR_PULL_MONOMIAL THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN EXISTS_TAC `(JJ:B->bool) CROSS {h:num | h < s}` THEN
  ASM_SIMP_TAC[ABC_POLAR_PULL_IN; ABC_WITT_INV_DERIV_WP]));;

let ABC_POLAR_HOMOG_ENCODE = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) i.
        prime p /\ ~(p = 2) /\ FINITE JJ
        ==> abc_witt_w_homog p s k (abc_witt_wt p) (&1)
              (abc_polar_encode (abc_witt_w p s (poly_ring k (:B#num))) JJ A
                                (abc_witt_wx k s) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_encode] THEN
  MATCH_MP_TAC ABC_WITT_W_HOMOG_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_INT; ABC_WITT_WX_IN_CARRIER] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `abc_witt_wt p:B#num->real`;
                 `&0`; `&1`;
                 `ring_of_int (abc_witt_w p s (poly_ring (k:K ring) (:B#num)))
                              ((A:A->B->int) i j)`;
                 `abc_witt_wx (k:K ring) s (j:B)`] ABC_WITT_W_HOMOG_MUL) THEN
  REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_HOMOG_WX] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`;
                 `poly_ring (k:K ring) (:B#num)`;
                 `poly_const (k:K ring):K->(B#num->num)->K`] ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_RING_OF_INT;
    ABC_WITT_W_HOMOG_MAP_C]);;

let ABC_POLAR_PULL_HOMOG = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) d f.
        prime p /\ ~(p = 2) /\ FINITE JJ /\
        f IN ring_carrier(abc_witt_wp k s) /\
        abc_witt_homog k (abc_witt_wt p) d f
        ==> abc_witt_homog k (abc_witt_wt p) d (abc_polar_pull k p s JJ A f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `k:K ring`; `\x:K. x`;
                 `abc_witt_wt p:B#num->real`; `d:real`; `f:(A#num->num)->K`;
                 `abc_polar_encode (abc_witt_w p s (poly_ring (k:K ring) (:B#num)))
                    (JJ:B->bool) (A:A->B->int) (abc_witt_wx k s)`]
         ABC_WITT_HOMOG_WAEVAL_WT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ABC_POLAR_HOMOG_ENCODE; abc_polar_pull; o_DEF; ETA_AX] THEN
  ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_POLAR_ENCODE_IN]);;

let ABC_POLAR_PULL_DEG = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) d f.
        prime p /\ ~(p = 2) /\ FINITE JJ /\
        f IN ring_carrier(abc_witt_wp k s) /\
        abc_witt_deg k (abc_witt_wt p) d f
        ==> abc_witt_deg k (abc_witt_wt p) d (abc_polar_pull k p s JJ A f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `k:K ring`; `\x:K. x`;
                 `abc_witt_wt p:B#num->real`; `d:real`; `f:(A#num->num)->K`;
                 `abc_polar_encode (abc_witt_w p s (poly_ring (k:K ring) (:B#num)))
                    (JJ:B->bool) (A:A->B->int) (abc_witt_wx k s)`]
         ABC_WITT_DEG_WAEVAL_WT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ABC_POLAR_HOMOG_ENCODE; ABC_WITT_W_HOMOG_DEG; abc_polar_pull;
    o_DEF; ETA_AX] THEN ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_POLAR_ENCODE_IN]);;
