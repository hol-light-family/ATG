(* ========================================================================= *)
(* Invariant Taylor expansion: Witt translation by a formal increment gives  *)
(* the invariant derivatives abc_witt_inv_deriv p s r m, indexed by          *)
(* monomials m in the increment variables. Their product rule, the Taylor    *)
(* formula ABC_WITT_WAEVAL_ADD, evaluation as increment coefficient          *)
(* extraction, compatibility with translations and the commutativity of      *)
(* invariant derivatives (paragraph 2 of the paper, Substitution and         *)
(* translation).                                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml and ABC/abc_witt_eval.ml; the         *)
(*   standing hypotheses are prime p /\ ~(p = 2) and                         *)
(*   f IN ring_carrier(abc_witt_wp r s).                                     *)
(* - abc_witt_inv_support p s r f is the set of the multi-indices m with     *)
(*   abc_witt_inv_deriv p s r m f nonzero (the support of                    *)
(*   tr_mv_polynomial_sum_alg_equiv (abc_witt_coadd p s r f)); its           *)
(*   finiteness is ABC_WITT_FINITE_INV_SUPPORT.                              *)
(* - Sums over the antidiagonal of m are ring_sum over the pairs (m1,m2)     *)
(*   with monomial_mul m1 m2 = m, for m of finite support. Sums over a set   *)
(*   t are ring_sum with the hypothesis FINITE t.                            *)
(* - Taylor's formula uses the monomial                                      *)
(*   tr_mv_polynomial_monomial r m (ring_1 r) in the increment variables;    *)
(*   x + y for tuples of Witt vectors is the slotwise-in-i Witt sum          *)
(*   (\i. ring_add (abc_witt_w p s a) (x i) (y i)).                          *)
(* - The proofs use the coefficient calculus of                              *)
(*   ABC/abc_witt_weights_coeff_l.ml; Taylor's formula ABC_WITT_WAEVAL_ADD   *)
(*   is the evaluation along the two blocks of variables                     *)
(*   (TR_MV_POLYNOMIAL_EVAL2_HOM_SUM_ALG_EQUIV of                            *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml). ABC_WITT_INV_DERIV_COMM is      *)
(*   proved by evaluating at the generic point abc_witt_wx                   *)
(*   (ABC_WITT_INV_DERIV_GENERIC) and using ABC_WITT_SHIFT_INV_DERIV and     *)
(*   ABC_WITT_COEFF_INV_DERIV_COMM over the polynomial ring.                 *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_eval.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
needs "ABC/abc_witt_weights_coeff_l.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_witt_inv_support = new_definition
 `abc_witt_inv_support (p:num) (s:num) (r:A ring) (f:(V#num->num)->A) =
        {m:V#num->num | ~(abc_witt_inv_deriv p s r m f = poly_0 r)}`;;
let ABC_WITT_MEM_INV_SUPPORT_IFF = prove
 (`!p s (r:A ring) (f:(V#num->num)->A) m.
        m IN abc_witt_inv_support p s r f <=>
        ~(abc_witt_inv_deriv p s r m f = poly_0 r)`,
  REWRITE_TAC[abc_witt_inv_support; IN_ELIM_THM]);;
let ABC_WITT_FINITE_INV_SUPPORT = prove
 (`!p s (r:A ring) (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> FINITE(abc_witt_inv_support p s r f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_witt_inv_support; abc_witt_inv_deriv; ABC_WITT_COEFF_L_APPLY] THEN
  MP_TAC(ISPECL [`r:A ring`; `abc_witt_coadd p s r (f:(V#num->num)->A)`]
    ABC_WITT_SUM_ALG_EQUIV_IN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; abc_witt_coadd; ABC_WITT_WAEVAL_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial]);;

let ABC_WITT_COADD_POLYNOMIAL = prove
 (`!p s (r:A ring) (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_coadd p s r f IN
            ring_carrier(poly_ring r (:(V#num)+(V#num)))`,
  REWRITE_TAC[abc_witt_coadd; ABC_WITT_WAEVAL_IN_CARRIER]);;
let ABC_WITT_RENAME_WX_IN_CARRIER = prove
 (`!p s (r:A ring) (g:V#num->U) (i:V).
        prime p /\ ~(p = 2)
        ==> (tr_mv_polynomial_rename r g o abc_witt_wx r s i) IN
            ring_carrier(abc_witt_w p s (poly_ring r (:U)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_MAP_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (r:A ring) (:V#num)` THEN
  ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM]);;

let ABC_WITT_COADD_HOM = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2)
        ==> ring_homomorphism(poly_ring r (:V#num),poly_ring r (:(V#num)+(V#num)))
                             (abc_witt_coadd p s r)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[abc_witt_coadd] THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC ABC_WITT_RING_HOMOMORPHISM_WAEVAL THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[RING_ADD; ABC_WITT_RENAME_WX_IN_CARRIER]);;

let ABC_WITT_COADD_VARS = prove
 (`!p s (r:A ring) (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_coadd p s r f IN
            ring_carrier(poly_ring r {u:(V#num)+(V#num) | tr_sum_elim (SND:V#num->num) (SND:V#num->num) u < s})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coadd; abc_witt_waeval] THEN
  MATCH_MP_TAC POLY_EXTEND_IN_SUBRING THEN
  SIMP_TAC[POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:V#num->num` THEN REWRITE_TAC[POLY_CONST] THEN
    UNDISCH_TAC `f IN ring_carrier(abc_witt_wp (r:A ring) s:((V#num->num)->A)ring)` THEN
    SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
             ring_powerseries];
    ASM_SMT_TAC[ABC_WITT_W_ADD_SUBRING; POLY_RING_SUBRING_OF_POLY_RING;
      ABC_WITT_RENAME_WX_IN_CARRIER; o_THM; abc_witt_wx; TR_MV_POLYNOMIAL_RENAME_VAR; POLY_VAR;
      tr_sum_elim; poly_0; TR_MV_POLYNOMIAL_RENAME_CONST; RING_0; POLY_CONST]]);;

let ABC_WITT_COEFF_L_WP = prove
 (`!(r:A ring) s (m:V#num->num) (Q:((V#num)+(V#num)->num)->A).
        Q IN ring_carrier(poly_ring r {u:(V#num)+(V#num) | tr_sum_elim (SND:V#num->num) (SND:V#num->num) u < s})
        ==> abc_witt_coeff_l m Q IN ring_carrier(abc_witt_wp r s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; poly_vars;
              UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_WITT_COEFF_L_POLYNOMIAL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:V#num->num` THEN REWRITE_TAC[ABC_WITT_COEFF_COEFF_L] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tr_sum_elim (m:V#num->num) (n:V#num->num)`) THEN
    ASM_REWRITE_TAC[TR_SUM_ELIM_MONOMIAL_VARS; SUBSET; IN_ELIM_THM;
                    IN_UNION; IN_IMAGE] THEN
    MESON_TAC[tr_sum_elim]]);;

let ABC_WITT_INV_DERIV_WP = prove
 (`!p s (r:A ring) m (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_inv_deriv p s r m f IN ring_carrier(abc_witt_wp r s)`,
  ASM_SMT_TAC[abc_witt_inv_deriv; ABC_WITT_COEFF_L_WP; ABC_WITT_COADD_VARS]);;
let ABC_WITT_RING_SUM_WP = prove
 (`!(r:A ring) s (t:K->bool) (u:K->(V#num->num)->A).
        FINITE t /\ (!k. k IN t ==> u k IN ring_carrier(abc_witt_wp r s))
        ==> ring_sum (abc_witt_wp r s) t u = ring_sum (poly_ring r (:V#num)) t u`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; abc_witt_wp; POLY_RING_CLAUSES;
    IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_WITT_INV_DERIV_MUL = prove
 (`!p s (r:A ring) m (f:(V#num->num)->A) g.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\ FINITE(monomial_vars m)
        ==> abc_witt_inv_deriv p s r m (poly_mul r f g) =
            ring_sum (abc_witt_wp r s) {(m1,m2) | monomial_mul m1 m2 = m}
              (\(m1,m2). poly_mul r (abc_witt_inv_deriv p s r m1 f)
                                    (abc_witt_inv_deriv p s r m2 g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!q:(V#num->num)->A. q IN ring_carrier(abc_witt_wp r s)
                ==> q IN ring_carrier(poly_ring r (:V#num))` ASSUME_TAC THENL
   [SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_inv_deriv] THEN
  SUBGOAL_THEN
   `abc_witt_coadd p s r (poly_mul r f g) =
    poly_mul r (abc_witt_coadd p s r f) (abc_witt_coadd p s r (g:(V#num->num)->A))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; POLY_RING_CLAUSES; ABC_WITT_COADD_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial r (abc_witt_coadd p s r (f:(V#num->num)->A)) /\
    ring_polynomial r (abc_witt_coadd p s r (g:(V#num->num)->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; abc_witt_coadd; ABC_WITT_WAEVAL_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_COEFF_L_MUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_WITT_RING_SUM_WP THEN
  ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[RING_MUL; ABC_WITT_COEFF_L_WP; ABC_WITT_COADD_VARS; abc_witt_wp; POLY_RING_CLAUSES]);;
let ABC_WITT_COEFF_INV_DERIV = prove
 (`!p s (r:A ring) m n (f:(V#num->num)->A).
        abc_witt_inv_deriv p s r n f m =
        abc_witt_coadd p s r f (tr_sum_elim n m)`,
  REWRITE_TAC[abc_witt_inv_deriv; ABC_WITT_COEFF_COEFF_L]);;
let ABC_WITT_RENAME_SWAP_WX = prove
 (`!(r:A ring) s (i:V).
        tr_mv_polynomial_rename r (tr_sum_swap:(V#num)+(V#num)->(V#num)+(V#num)) o
        (tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o abc_witt_wx r s i) =
        tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o abc_witt_wx r s i /\
        tr_mv_polynomial_rename r (tr_sum_swap:(V#num)+(V#num)->(V#num)+(V#num)) o
        (tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o abc_witt_wx r s i) =
        tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o abc_witt_wx r s i`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[o_THM; abc_witt_wx; TR_MV_POLYNOMIAL_RENAME_VAR;
    tr_sum_swap; poly_0; TR_MV_POLYNOMIAL_RENAME_CONST; RING_0]);;

(* The image of a co-addition under a ring homomorphism g out of the          *)
(* polynomial ring in the two blocks of variables: g is applied to the two   *)
(* renamed vectors of variables.                                             *)

let ABC_WITT_HOM_COADD = prove
 (`!p s (r:A ring) (b:B ring) g k (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\
        ring_homomorphism(poly_ring r (:(V#num)+(V#num)),b) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = k c) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> g (abc_witt_coadd p s r f) =
            abc_witt_waeval (r,b) k
              (\i. ring_add (abc_witt_w p s b)
                     (g o tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o
                      abc_witt_wx r s i)
                     (g o tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o
                      abc_witt_wx r s i))
              f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coadd] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
   [`r:A ring`; `poly_ring (r:A ring) (:(V#num)+(V#num))`; `b:B ring`]
   ABC_WITT_ALG_HOM_WAEVAL) o lhand o snd) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WP_RING_POLYNOMIAL] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[RING_ADD; ABC_WITT_RENAME_WX_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:(V#num)+(V#num))`;
                 `b:B ring`; `g:(((V#num)+(V#num)->num)->A)->B`] ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
                 ABC_WITT_RENAME_WX_IN_CARRIER]) THEN
  REWRITE_TAC[abc_witt_waeval] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `(:V#num)` THEN
  ASM_SIMP_TAC[IN_UNIV; o_THM; GSYM RING_POLYNOMIAL; ABC_WITT_WP_RING_POLYNOMIAL] THEN
  GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  ASM_SMT_TAC[RING_ADD; ABC_WITT_W_MAP_IN_CARRIER; ABC_WITT_RENAME_WX_IN_CARRIER]);;

let ABC_WITT_SWAP_COADD = prove
 (`!p s (r:A ring) (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> tr_mv_polynomial_rename r tr_sum_swap (abc_witt_coadd p s r f) =
            abc_witt_coadd p s r f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:(V#num)+(V#num))`;
    `tr_mv_polynomial_rename (r:A ring)
       (tr_sum_swap:(V#num)+(V#num)->(V#num)+(V#num))`;
    `poly_const (r:A ring):A->((V#num)+(V#num)->num)->A`; `f:(V#num->num)->A`]
   ABC_WITT_HOM_COADD) THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM; TR_MV_POLYNOMIAL_RENAME_CONST;
    ABC_WITT_RENAME_SWAP_WX] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[abc_witt_coadd; ABC_WITT_WAEVAL_CONGR; RING_ADD_SYM;
    ABC_WITT_RENAME_WX_IN_CARRIER]);;
let ABC_WITT_COEFF_INV_DERIV_COMM = prove
 (`!p s (r:A ring) m n (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_inv_deriv p s r n f m = abc_witt_inv_deriv p s r m f n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_WITT_COEFF_INV_DERIV] THEN
  MP_TAC(SPEC_ALL ABC_WITT_SWAP_COADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [GSYM th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `tr_sum_swap:(V#num)+(V#num)->(V#num)+(V#num)`;
                 `abc_witt_coadd p s r (f:(V#num->num)->A)`;
                 `tr_sum_elim (n:V#num->num) (m:V#num->num)`]
    TR_MV_POLYNOMIAL_RENAME_INJ_APPLY) THEN
  REWRITE_TAC[TR_SUM_SWAP_INJ; abc_witt_coadd; ABC_WITT_WAEVAL_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!w:(V#num)+(V#num). w IN IMAGE tr_sum_swap (:(V#num)+(V#num))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    EXISTS_TAC `tr_sum_swap(w:(V#num)+(V#num)):(V#num)+(V#num)` THEN
    SPEC_TAC(`w:(V#num)+(V#num)`,`w:(V#num)+(V#num)`) THEN
    REWRITE_TAC[FORALL_SUM_THM; tr_sum_swap];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM; FORALL_SUM_THM; tr_sum_swap; tr_sum_elim]);;
let ABC_WITT_MAP_RENAME_WX = prove
 (`!(r:A ring) (a:B ring) g s (i:V) (k:V#num->U).
        ring_homomorphism(r,a) g
        ==> (\q. g o q) o (tr_mv_polynomial_rename r k o abc_witt_wx r s i) =
            tr_mv_polynomial_rename a k o abc_witt_wx a s i`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[o_THM; abc_witt_wx;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; TR_MV_POLYNOMIAL_RENAME_VAR; poly_0;
    ABC_WITT_MAP_POLY_VAR; TR_MV_POLYNOMIAL_RENAME_CONST; RING_0; ABC_WITT_MAP_POLY_CONST]);;

let ABC_WITT_MAP_COADD = prove
 (`!p s (r:A ring) (a:B ring) g (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) g /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> g o abc_witt_coadd p s r f = abc_witt_coadd p s a (g o f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coadd] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:B ring`; `g:A->B`;
    `\i:V. ring_add (abc_witt_w p s (poly_ring (r:A ring) (:(V#num)+(V#num))))
                          (tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o abc_witt_wx r s i)
                          (tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o abc_witt_wx r s i)`; `f:(V#num->num)->A`]
    ABC_WITT_MAP_WAEVAL) THEN
  ASM_SIMP_TAC[ABC_WITT_WP_RING_POLYNOMIAL] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[RING_ADD; ABC_WITT_RENAME_WX_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_WITT_WAEVAL_CONGR THEN X_GEN_TAC `i:V` THEN BETA_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:(V#num)+(V#num))`; `poly_ring (a:B ring) (:(V#num)+(V#num))`;
                 `\q:((V#num)+(V#num)->num)->A. (g:A->B) o q`] ABC_WITT_W_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
    ABC_WITT_RENAME_WX_IN_CARRIER;
    ISPECL [`r:A ring`; `a:B ring`; `g:A->B`] ABC_WITT_MAP_RENAME_WX]));;
let ABC_WITT_MAP_INV_DERIV = prove
 (`!p s (r:A ring) (a:B ring) g m (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) g /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> g o abc_witt_inv_deriv p s r m f =
            abc_witt_inv_deriv p s a m (g o f)`,
  ASM_SMT_TAC[abc_witt_inv_deriv; ABC_WITT_COEFF_L_MAP; ABC_WITT_MAP_COADD]);;
let ABC_WITT_INV_DERIV_C = prove
 (`!p s (r:A ring) (m:V#num->num) c.
        prime p /\ ~(p = 2) /\ c IN ring_carrier r
        ==> abc_witt_inv_deriv p s r m (poly_const r c) =
            if monomial_1 = m then poly_const r c else poly_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_inv_deriv; abc_witt_coadd] THEN
  ASM_SMT_TAC[ABC_WITT_WAEVAL_C; RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_COEFF_L_APPLY;
    ABC_WITT_SUM_ALG_EQUIV_CONST; poly_const; POLY_RING_CLAUSES]);;

let ABC_WITT_EXTEND_RENAME_WX = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) (k:V#num->U) e i.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        x i IN ring_carrier(abc_witt_w p s a) /\ (!u. e u IN ring_carrier a) /\
        (!v. SND v < s ==> e (k v) = x (FST v) (SND v))
        ==> poly_extend (r,a) h e o
            (tr_mv_polynomial_rename r k o abc_witt_wx r s i) = x i`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[o_THM; abc_witt_wx;
    TR_MV_POLYNOMIAL_RENAME_VAR; POLY_EXTEND_VAR; poly_0; TR_MV_POLYNOMIAL_RENAME_CONST;
    RING_0; POLY_EXTEND_CONST; RING_HOMOMORPHISM_0; ABC_WITT_W_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Taylor's formula.                                                         *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_AEVAL_COADD = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) y f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s a)) /\
        (!i. y i IN ring_carrier(abc_witt_w p s a)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> poly_extend (r,a) h
              (tr_sum_elim (\v. y (FST v) (SND v)) (\v. x (FST v) (SND v)))
              (abc_witt_coadd p s r f) =
            abc_witt_waeval (r,a) h
              (\i. ring_add (abc_witt_w p s a) (x i) (y i)) f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `e = tr_sum_elim (\v:V#num. (y:V->num->B) (FST v) (SND v))
                            (\v:V#num. (x:V->num->B) (FST v) (SND v))` THEN
  SUBGOAL_THEN `!u:(V#num)+(V#num). e u IN ring_carrier(a:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[FORALL_SUM_THM; tr_sum_elim] THEN
    ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `r:A ring`; `a:B ring`;
    `poly_extend (r:A ring,a:B ring) h (e:(V#num)+(V#num)->B)`; `h:A->B`;
    `f:(V#num->num)->A`] ABC_WITT_HOM_COADD) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ABC_WITT_WAEVAL_CONGR THEN X_GEN_TAC `i:V` THEN BETA_TAC THEN
  BINOP_TAC THEN MATCH_MP_TAC ABC_WITT_EXTEND_RENAME_WX THEN
  ASM_SMT_TAC[tr_sum_elim]);;
let ABC_WITT_EXTEND_RENAME = prove
 (`!(r:A ring) (a:B ring) h (e:W->B) (g:V->W) q.
        ring_homomorphism(r,a) h /\ (!w. e w IN ring_carrier a) /\
        ring_polynomial r q
        ==> poly_extend (r,a) h e (tr_mv_polynomial_rename r g q) =
            poly_extend (r,a) h (e o g) q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:W)`; `a:B ring`;
                 `poly_const (r:A ring):A->(W->num)->A`; `(:V)`;
                 `\i:V. poly_var (r:A ring) ((g:V->W) i)`;
                 `poly_extend (r:A ring,a:B ring) h (e:W->B)`; `q:(V->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_POLY_EXTEND;
                 SUBSET; FORALL_IN_IMAGE; POLY_RING_CLAUSES;
                 IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:V)` THEN
  ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR;
               POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_WITT_COEFF_L_SUPPORT_FINITE = prove
 (`!(r:A ring) (Q:((V+W)->num)->A) m.
        ring_polynomial r Q /\ ~(abc_witt_coeff_l m Q = poly_0 r)
        ==> FINITE(monomial_vars m)`,
  ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE; FUN_EQ_THM; ABC_WITT_COEFF_COEFF_L;
    poly_0; poly_const; TR_SUM_ELIM_MONOMIAL_FINITE]);;

let ABC_WITT_WAEVAL_ADD = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) y f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s a)) /\
        (!i. y i IN ring_carrier(abc_witt_w p s a)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,a) h
              (\i. ring_add (abc_witt_w p s a) (x i) (y i)) f =
            ring_sum a (abc_witt_inv_support p s r f)
              (\m. ring_mul a
                     (abc_witt_waeval (r,a) h x (abc_witt_inv_deriv p s r m f))
                     (abc_witt_waeval (r,a) h y
                        (tr_mv_polynomial_monomial r m (ring_1 r))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM ABC_WITT_AEVAL_COADD] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:B ring`; `h:A->B`;
                 `\v:V#num. (y:V->num->B) (FST v) (SND v)`;
                 `\v:V#num. (x:V->num->B) (FST v) (SND v)`;
                 `abc_witt_coadd p s r (f:(V#num->num)->A)`]
    TR_MV_POLYNOMIAL_EVAL2_HOM_SUM_ALG_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[abc_witt_coadd; ABC_WITT_WAEVAL_IN_CARRIER] THEN
    ASM_MESON_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC LAND_CONV [poly_extend] THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_MONOMIAL; RING_1] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_PRODUCT; abc_witt_inv_support; abc_witt_inv_deriv;
    abc_witt_coeff_l; abc_witt_waeval; POLY_RING_CLAUSES]);;
let ABC_WITT_WAEVAL_ADD_OF_SUBSET = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) y f t.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s a)) /\
        (!i. y i IN ring_carrier(abc_witt_w p s a)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        FINITE t /\ abc_witt_inv_support p s r f SUBSET t
        ==> abc_witt_waeval (r,a) h
              (\i. ring_add (abc_witt_w p s a) (x i) (y i)) f =
            ring_sum a t
              (\m. ring_mul a
                     (abc_witt_waeval (r,a) h x (abc_witt_inv_deriv p s r m f))
                     (abc_witt_waeval (r,a) h y
                        (tr_mv_polynomial_monomial r m (ring_1 r))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_WAEVAL_ADD] THEN
  ASM_SMT_TAC[RING_SUM_SUPERSET; ABC_WITT_MEM_INV_SUPPORT_IFF; poly_0; ABC_WITT_WAEVAL_C; RING_0;
    RING_HOMOMORPHISM_0; RING_MUL_LZERO; ABC_WITT_WAEVAL_IN_CARRIER]);;
let ABC_WITT_WAEVAL_INV_DERIV_GEN = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) m f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s a)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,a) h x (abc_witt_inv_deriv p s r m f) =
            abc_witt_waeval (r,poly_ring a (:V#num)) (poly_const a o h)
              (\i. ring_add (abc_witt_w p s (poly_ring a (:V#num)))
                            (poly_const a o x i) (abc_witt_wx a s i)) f m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. (x:V->num->B) i j IN ring_carrier a` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (abc_witt_coadd p s r (f:(V#num->num)->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; ABC_WITT_COADD_VARS];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_inv_deriv] THEN
  GEN_REWRITE_TAC LAND_CONV [abc_witt_waeval] THEN
  ASM_SIMP_TAC[ABC_WITT_AEVAL_COEFF_L_COEFF] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (a:B ring) (:V#num)`;
                 `(poly_const (a:B ring) o (h:A->B)):A->(V#num->num)->B`;
                 `\i:V. (poly_const (a:B ring):B->(V#num->num)->B) o (x:V->num->B) i`;
                 `abc_witt_wx (a:B ring) s:V->num->(V#num->num)->B`;
                 `f:(V#num->num)->A`] ABC_WITT_AEVAL_COADD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER; RING_HOMOMORPHISM_COMPOSE;
     RING_HOMOMORPHISM_POLY_CONST];
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
  AP_THM_TAC THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `{u:(V#num)+(V#num) | tr_sum_elim (SND:V#num->num) (SND:V#num->num) u < s}` THEN
  ASM_SIMP_TAC[FORALL_SUM_THM; IN_ELIM_THM; tr_sum_elim; o_THM; ABC_WITT_COADD_VARS] THEN
  ASM_SMT_TAC[POLY_VAR_UNIV; POLY_CONST; ABC_WITT_SLOT_WX]);;

let ABC_WITT_WAEVAL_INV_DERIV_SELF = prove
 (`!p s (r:A ring) (x:V->num->A) m f.
        prime p /\ ~(p = 2) /\
        (!i. x i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,r) I x (abc_witt_inv_deriv p s r m f) =
            abc_witt_shift p s r x f m`,
  ASM_SMT_TAC[ABC_WITT_WAEVAL_INV_DERIV_GEN; RING_HOMOMORPHISM_I; I_O_ID; abc_witt_shift]);;

let ABC_WITT_CONSTANT_COEFF_INV_DERIV = prove
 (`!p s (r:A ring) m (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_inv_deriv p s r m f monomial_1 = f m`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[ABC_WITT_WAEVAL_ZERO; RING_HOMOMORPHISM_I; I_THM; ABC_WITT_WAEVAL_INV_DERIV_SELF;
    RING_0; ABC_WITT_SHIFT_ZERO; ABC_WITT_WP_RING_POLYNOMIAL; ABC_WITT_INV_DERIV_WP]);;
let ABC_WITT_INV_DERIV_ZERO = prove
 (`!p s (r:A ring) (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_inv_deriv p s r monomial_1 f = f`,
  ASM_SMT_TAC[FUN_EQ_THM; ABC_WITT_COEFF_INV_DERIV_COMM; ABC_WITT_CONSTANT_COEFF_INV_DERIV]);;
let ABC_WITT_MAP_WP = prove
 (`!(r:A ring) (a:B ring) g s (f:(V#num->num)->A).
        ring_homomorphism(r,a) g /\ f IN ring_carrier(abc_witt_wp r s)
        ==> g o f IN ring_carrier(abc_witt_wp a s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_wp] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) {v:V#num | SND v < s}`;
                 `poly_ring (a:B ring) {v:V#num | SND v < s}`;
                 `\q:(V#num->num)->A. (g:A->B) o q`; `f:(V#num->num)->A`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
  ASM_MESON_TAC[abc_witt_wp]);;

let ABC_WITT_INV_DERIV_GENERIC = prove
 (`!p s (r:A ring) m (g:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ g IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_inv_deriv p s r m g =
            abc_witt_shift p s (poly_ring r (:V#num)) (abc_witt_wx r s)
                           (poly_const r o g) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:num`;
                 `abc_witt_inv_deriv p s r m (g:(V#num->num)->A)`]
    ABC_WITT_WAEVAL_WX) THEN
  ASM_SIMP_TAC[ABC_WITT_INV_DERIV_WP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_INV_DERIV_GEN; RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WX_IN_CARRIER;
    abc_witt_shift; abc_witt_waeval] THEN
  AP_THM_TAC THEN ASM_SMT_TAC[POLY_EXTEND_COMPOSE_COEFFS; RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_WITT_SHIFT_INV_DERIV = prove
 (`!p s (r:A ring) (z:V->num->A) m f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z (abc_witt_inv_deriv p s r m f) =
            abc_witt_inv_deriv p s r m (abc_witt_shift p s r z f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(poly_const r o (f:(V#num->num)->A)) IN
                ring_carrier(abc_witt_wp (poly_ring (r:A ring) (:V#num)) s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_MAP_WP; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `m:V#num->num`;
                 `abc_witt_shift p s r (z:V->num->A) f`]
    ABC_WITT_INV_DERIV_GENERIC) THEN
  ASM_SIMP_TAC[ABC_WITT_SHIFT_WP] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V#num)`;
                 `poly_const (r:A ring):A->(V#num->num)->A`;
                 `z:V->num->A`; `f:(V#num->num)->A`] ABC_WITT_MAP_SHIFT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_SHIFT_SHIFT; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER;
    abc_witt_shift] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V#num)`;
                 `poly_const (r:A ring):A->(V#num->num)->A`;
                 `\i:V. ring_add (abc_witt_w p s (poly_ring (r:A ring) (:V#num))) (poly_const r o (z:V->num->A) i)
                          (abc_witt_wx r s i)`;
                 `m:V#num->num`;
                 `f:(V#num->num)->A`] ABC_WITT_WAEVAL_INV_DERIV_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_SHIFT_VEC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_witt_waeval] THEN AP_THM_TAC THEN ASM_SMT_TAC[POLY_EXTEND_COMPOSE_COEFFS;
    RING_HOMOMORPHISM_POLY_CONST]);;
let ABC_WITT_INV_DERIV_COMM = prove
 (`!p s (r:A ring) m n (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_inv_deriv p s r m (abc_witt_inv_deriv p s r n f) =
            abc_witt_inv_deriv p s r n (abc_witt_inv_deriv p s r m f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(poly_const r o (f:(V#num->num)->A)) IN
                ring_carrier(abc_witt_wp (poly_ring (r:A ring) (:V#num)) s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_MAP_WP; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. abc_witt_inv_deriv p s r m (abc_witt_inv_deriv p s r n f) =
          abc_witt_inv_deriv p s (poly_ring (r:A ring) (:V#num)) n
            (abc_witt_shift p s (poly_ring (r:A ring) (:V#num)) (abc_witt_wx r s)
               (poly_const r o (f:(V#num->num)->A))) m`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `m:V#num->num`;
                   `abc_witt_inv_deriv p s r n (f:(V#num->num)->A)`]
      ABC_WITT_INV_DERIV_GENERIC) THEN
    ASM_SIMP_TAC[ABC_WITT_INV_DERIV_WP] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V#num)`;
                   `poly_const (r:A ring):A->(V#num->num)->A`;
                   `n:V#num->num`; `f:(V#num->num)->A`] ABC_WITT_MAP_INV_DERIV) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ABC_WITT_SHIFT_INV_DERIV; ABC_WITT_WX_IN_CARRIER] THEN REFL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_COEFF_INV_DERIV_COMM THEN
  ASM_SIMP_TAC[ABC_WITT_SHIFT_WP; ABC_WITT_WX_IN_CARRIER]);;
