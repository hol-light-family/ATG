(* ========================================================================= *)
(* Support lemmas of the proofs of Beal/beal_degree_tensor.ml, in a file of  *)
(* their own to keep that file below 2000 lines: the lemmas that do not      *)
(* mention the constants of that file. No definition.                        *)
(*                                                                           *)
(*   BEAL_DEG_TENSOR_FLEX        the price of a price model is a flexible    *)
(*                               price and a price over a field with an      *)
(*                               ultrametric absolute value                  *)
(*   BEAL_DEG_TENSOR_ATOM_SIM    BEAL_CONE_LEG_GEN_SIM for a span without    *)
(*                               unit (BEAL_CONE_LEG_GEN_SIM needs a leg):   *)
(*                               an atom whose coefficient functions lie in  *)
(*                               the span of the generators of another atom  *)
(*                               at the same site is simulated by it         *)
(*   BEAL_DEG_TENSOR_ATOM_FAM    an atom is a family                         *)
(*   BEAL_DEG_TENSOR_SPAN_SUM    the converse of                             *)
(*                               BEAL_CONE_ATSITE_SPAN_COEFF: a combination  *)
(*                               of the generators with integral             *)
(*                               coefficients is in the span                 *)
(*   BEAL_DEG_TENSOR_CANCEL      c b = (c ai) (a b) when ai a = 1            *)
(*   BEAL_DEG_TENSOR_HALF_OPT, _BOT_NE, _BOT_BOUND, _BOT_MAX_LE, _BOT_ADD_LE *)
(*                               elementary facts on the reals with a bottom *)
(*                               element (real option with rh_bot_le,        *)
(*                               rh_bot_add, rh_bot_max)                     *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_batch.ml (through it Beal/beal_cone_at_site.ml:    *)
(* BEAL_CONE_ATSITE_SPAN_COEFF; families, legs, the price model);            *)
(* Tensor/rh_price_defs.ml and Tensor/tr_tensor_layout_restrictions.ml       *)
(* through Beal/beal_prelude.ml.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_batch.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The price model.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_TENSOR_FLEX = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> rh_flex_price (beal_cone_pm_ring L) (beal_cone_pm_av L)
                          (beal_cone_pm_price L) /\
            rh_price (beal_cone_pm_ring L) tr_tensor_flat_width
                     (beal_cone_pm_av L) (beal_cone_pm_price L) /\
            field (beal_cone_pm_ring L) /\
            absolute_value (beal_cone_pm_ring L) (beal_cone_pm_av L) /\
            nonarchimedean_absolute_value (beal_cone_pm_ring L)
                                          (beal_cone_pm_av L)`,
  ASM_SMT_TAC[BEAL_CONE_PM_PLANE_PRICE; BEAL_CONE_PM_FIELD; BEAL_CONE_PM_ULTRA;
    rh_plane_price; RH_PRICE_FLEX_PRICE; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

(* ------------------------------------------------------------------------- *)
(* Atoms at one site and spans.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_TENSOR_ATOM_SIM = prove
 (`!(L:beal_pm) X D E f g a.
        beal_cone_price_model L /\ FINITE D /\ FINITE E /\
        (!i x. i IN E /\ x IN X
               ==> g i x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!k. k IN D ==> f k IN beal_cone_leg_span L X {g i | i IN E})
        ==> beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X
              (beal_cone_fam_atom a E g) (beal_cone_fam_atom a D f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN D
        ==> ?c. (!i. i IN E ==> c i IN beal_cone_pm_int (L:beal_pm)) /\
                (!x. x IN X
                     ==> (f:idx->idx->A) j x =
                         ring_sum (beal_cone_pm_ring L) E
                           (\i. ring_mul (beal_cone_pm_ring L)
                                  (c i) ((g:idx->idx->A) i x)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_ATSITE_SPAN_COEFF; ETA_AX];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:idx->idx->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j i. j IN D /\ i IN E
          ==> (c:idx->idx->A) j i IN ring_carrier (beal_cone_pm_ring L) /\
              c j i IN ring_carrier
                (subring_generated (beal_cone_pm_ring L)
                                   (beal_cone_pm_int (L:beal_pm)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_pm_int_ring; BEAL_CONE_PM_INT_RING_CARRIER;
     BEAL_CONE_PM_MEM_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cone_fam_sim; beal_cone_fam_atom; beal_cone_fam_lay;
    beal_cone_fam_idx; beal_cone_fam_coeff; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  EXISTS_TAC `\p. (c:idx->idx->A) (ixsnd p) (ixfst p)` THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:real^2` THEN
    ASM_SIMP_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_SYM]]);;

let BEAL_DEG_TENSOR_ATOM_FAM = prove
 (`!(k:A ring) X D f a.
        FINITE D /\
        (!i x. i IN D /\ x IN X ==> f i x IN ring_carrier k)
        ==> beal_cone_fam k X (beal_cone_fam_atom a D f)`,
  ASM_SMT_TAC[beal_cone_fam; beal_cone_fam_atom; beal_cone_fam_idx;
    beal_cone_fam_coeff; TR_TENSOR_LAYOUT_REL_ATOM]);;

let BEAL_DEG_TENSOR_SPAN_SUM = prove
 (`!(L:beal_pm) X (E:B->bool) c g h.
        FINITE E /\ (!i. i IN E ==> c i IN beal_cone_pm_int L) /\
        (!i x. i IN E /\ x IN X
               ==> g i x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!x. x IN X
             ==> h x = ring_sum (beal_cone_pm_ring L) E
                         (\i. ring_mul (beal_cone_pm_ring L) (c i) (g i x)))
        ==> h IN beal_cone_leg_span L X {g i | i IN E}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET E
            ==> !h. (!x. x IN X
                         ==> h x =
                             ring_sum (beal_cone_pm_ring (L:beal_pm)) t
                               (\i:B. ring_mul (beal_cone_pm_ring L) (c i)
                                        ((g:B->idx->A) i x)))
                    ==> beal_cone_leg_spans L X {g i | i IN E} h`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_CLAUSES; BEAL_CONE_LEG_SPANS_ZERO];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:B`; `t:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `h':idx->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_ADD THEN
    MAP_EVERY EXISTS_TAC
     [`\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) ((c:B->A) i)
                 ((g:B->idx->A) i x)`;
      `\x:idx. ring_sum (beal_cone_pm_ring (L:beal_pm)) t
                 (\i:B. ring_mul (beal_cone_pm_ring L) (c i)
                          ((g:B->idx->A) i x))`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SMUL THEN
      MAP_EVERY EXISTS_TAC [`(c:B->A) i`; `(g:B->idx->A) i`] THEN
      ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[RING_SUM_CLAUSES; RING_MUL; BEAL_CONE_PM_MEM_INT]];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A cancellation identity.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_TENSOR_CANCEL = prove
 (`!(k:A ring) a ai b c:A.
        a IN ring_carrier k /\ ai IN ring_carrier k /\
        b IN ring_carrier k /\ c IN ring_carrier k /\
        ring_mul k ai a = ring_1 k
        ==> ring_mul k c b =
            ring_mul k (ring_mul k c ai) (ring_mul k a b)`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reals with a bottom element (real option).                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_TENSOR_HALF_OPT = prove
 (`!x y z. ~(x = NONE) /\ ~(y = NONE) /\ ~(z = NONE) /\
           rh_bot_unbot (&0) x <=
           (&1 - &1 / &2) * rh_bot_unbot (&0) y +
           &1 / &2 * rh_bot_unbot (&0) z
           ==> rh_bot_le x (rh_bot_max y z)`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_MAX; RH_BOT_LE; rh_bot_unbot;
              GSYM option_DISTINCT] THEN
  REAL_ARITH_TAC);;

let BEAL_DEG_TENSOR_BOT_NE = prove
 (`!u z t. ~(u = NONE) /\ rh_bot_le u (rh_bot_add z (SOME t))
           ==> ?a. z = SOME a`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_LE; GSYM option_DISTINCT;
    option_INJ] THEN
  MESON_TAC[]);;

let BEAL_DEG_TENSOR_BOT_BOUND = prove
 (`!z y t m a. rh_bot_le z (rh_bot_add y (SOME t)) /\ rh_bot_le y (SOME m) /\
               z = SOME a
               ==> a <= m + t`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_LE; GSYM option_DISTINCT;
    option_INJ] THEN
  REAL_ARITH_TAC);;

let BEAL_DEG_TENSOR_BOT_MAX_LE = prove
 (`!x y a b. rh_bot_le x (SOME a) /\ rh_bot_le y (SOME b)
             ==> rh_bot_le (rh_bot_max x y) (SOME (max a b))`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_MAX; RH_BOT_LE] THEN
  REAL_ARITH_TAC);;

let BEAL_DEG_TENSOR_BOT_ADD_LE = prove
 (`!x a b. rh_bot_le x (SOME a)
           ==> rh_bot_le (rh_bot_add x (SOME b)) (SOME (a + b))`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_LE] THEN
  REAL_ARITH_TAC);;

type_invention_error := false;;
