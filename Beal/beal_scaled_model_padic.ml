(* ========================================================================= *)
(* Copies of C_p in the laboratories of a scaled model. For a scaled model   *)
(* Z at the finite place v, an outer index i and a precision n,              *)
(* beal_sm_cp k v e f Z i n is a map from C_p to the arena field that is     *)
(* exact on the embedded number field, has algebraic values, turns the norm  *)
(* into the absolute value of the laboratory i to the power t i, and is      *)
(* additive, and multiplicative on the unit ball, up to av(p)^n. Its         *)
(* reduction beal_sm_sec k v e f Z x z in the stage rings (the p-adic        *)
(* shadow of x) is, along the total ultrafilter, compatible with the ring    *)
(* operations on the unit ball of C_p.                                       *)
(*                                                                           *)
(*   beal_sm_cp_lift_spec k v e f Z i n c   c is a copy of C_p in the        *)
(*                                          laboratory i at precision n      *)
(*   beal_sm_cp k v e f Z i n : cp->B       the chosen copy                  *)
(*   beal_sm_sec k v e f Z x z              the shadow of x in the stage     *)
(*                                          ring of z                        *)
(*   Two embeddings at a place: BEAL_SM_CP_LIFT_ALG_CL, _COMPLEX.            *)
(*   Algebraic elements and algebraically closed fields:                     *)
(*   BEAL_SM_CP_LIFT_MEM_RANGE, _MAP_ALG, _FACTOR.                           *)
(*   Errors in an ultrametric field, approximation:                          *)
(*   BEAL_SM_CP_LIFT_ADD_ERROR, _MUL_ERROR, _APPROX, _APPROX_COMPLEX.        *)
(*   A copy exists: BEAL_SM_CP_LIFT_EXISTS_SPEC.                             *)
(*   The laws of beal_sm_cp: BEAL_SM_CP_SPEC, _CP_ALG, _CP_EMBEDDING,        *)
(*   BEAL_SM_AV_CP, BEAL_SM_CP_ZERO, _CP_ONE, BEAL_SM_CP_MEM_O,              *)
(*   BEAL_SM_EVENTUALLY_CP_MEM.                                              *)
(*   The laws of beal_sm_sec: BEAL_SM_SEC (the typing: its value is in the   *)
(*   stage ring, for every x), BEAL_SM_SEC_ZERO, _ONE, _EMBEDDING,           *)
(*   _NAT_CAST, _ADD, _MUL, _POW.                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The embedding at the place is DATA: a pair (e,f) with                   *)
(*   beal_place_abs_emb k v e f (Beal/beal_lib_place_abs.ml: e a ring        *)
(*   homomorphism of k into the algebraic numbers, f an absolute value on    *)
(*   the algebraic numbers above the residue prime with                      *)
(*   f (e x) = tr_arith_fin_place_abv k v x on k). Every statement holds for *)
(*   every such pair; beal_sm_cp and beal_sm_sec take k, v, e, f as          *)
(*   arguments before the scaled model. For the number field of the          *)
(*   spectral inequality (inside the complex numbers) e is \x. x and f is    *)
(*   emb v (BEAL_PLACE_ABS_EMB_ID).                                          *)
(* - C_p is the completion pbeal_cp f = abv_completion (algebraic_numbers,f) *)
(*   (Beal/pbeal_m4_defs.ml; type cp), with its norm pbeal_cnorm f and the   *)
(*   embedding pbeal_cemb f of the algebraic numbers; the calculus of        *)
(*   Beal/pbeal_m4_cp.ml (PBEAL_M4_CP_..., for prime p /\ pbeal_pabs p f,    *)
(*   that is beal_pabs p f) applies. An element x of C_p is x:cp with        *)
(*   x IN ring_carrier (pbeal_cp f); x + y, x * y, -x, x - y, x ^ n, 0, 1,   *)
(*   casts are the ring operations of pbeal_cp f; the norm of x is           *)
(*   pbeal_cnorm f x; an element x of the number field, as an element of     *)
(*   C_p, is pbeal_cemb f (e x). No field is introduced by this file.        *)
(* - beal_sm_cp k v e f Z i n and beal_sm_sec k v e f Z are functions that   *)
(*   are only applied: nothing is said about their values outside the        *)
(*   carrier of pbeal_cp f. beal_sm_cp is the @ of the predicate             *)
(*   beal_sm_cp_lift_spec, a conjunction of five conditions.                 *)
(* - The arena field is beal_sm_ring Z; that y is algebraic is               *)
(*   algebraic_over (subfield_generated (beal_sm_ring Z) {},beal_sm_ring Z)  *)
(*   I y, the form of the condition BEAL_LM_MEM_O_OF_ALG of                  *)
(*   beal_lm_local_model; the absolute value of the laboratory i is          *)
(*   beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)); the power of the norm   *)
(*   with the exponent beal_sm_t Z i is rpow; the power av(p)^n is pow; a    *)
(*   total index is z, its precision is beal_lm_prec (SND z); eventually     *)
(*   along the total ultrafilter is eventually .. (beal_sm_uu Z).            *)
(* - The fields of characteristic 0 in BEAL_SM_CP_LIFT_MEM_RANGE, _MAP_ALG,  *)
(*   _FACTOR are ka:A ring, kb:B ring, with algebraically_closed_field ka    *)
(*   where ka is algebraically closed. The ultrametric field in              *)
(*   BEAL_SM_CP_LIFT_ADD_ERROR, _MUL_ERROR, _APPROX is kf:C ring with a      *)
(*   function nf and nonarchimedean_absolute_value kf nf; that g has dense   *)
(*   range is written out.                                                   *)
(* - BEAL_SM_CP_LIFT_ALG_CL, _COMPLEX, _APPROX_COMPLEX are stated for two    *)
(*   pairs (e,f) and (e',f') at the place: the second field is the           *)
(*   algebraic numbers measured by f', its completion is pbeal_cp f'. So     *)
(*   BEAL_SM_CP_LIFT_ALG_CL is the conjugacy of two embeddings at a place    *)
(*   (BEAL_PLACE_ABS_EMB_CONJUGATE of Beal/beal_lib_place_abs.ml),           *)
(*   BEAL_SM_CP_LIFT_COMPLEX is its isometric extension to the completions,  *)
(*   and BEAL_SM_CP_LIFT_APPROX_COMPLEX produces a map cp->complex with      *)
(*   algebraic values.                                                       *)
(* - The typing is explicit: x IN ring_carrier (pbeal_cp f) for x in C_p,    *)
(*   x IN ring_carrier k for x in the number field,                          *)
(*   x IN ring_carrier (ring_of_integers k) for an integer of it,            *)
(*   membership in the carriers of kf, ka; field kf in                       *)
(*   BEAL_SM_CP_LIFT_ADD_ERROR, _MUL_ERROR, _APPROX.                         *)
(* - The hypothesis of every statement about beal_sm_cp and beal_sm_sec is   *)
(*   beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f          *)
(*   (BEAL_SM_SEC has the first only).                                       *)
(*                                                                           *)
(* Inputs: Beal/beal_scaled_model.ml; Beal/beal_lib_place_abs.ml             *)
(* (beal_place_abs_emb); Beal/beal_gauss_price_at.ml (beal_gauss_pow_abs,    *)
(* for the proof of BEAL_SM_CP_LIFT_EXISTS_SPEC); Beal/pbeal_m4_prelude.ml   *)
(* and Beal/pbeal_m4_cp.ml (the completion pbeal_cp f and its calculus,      *)
(* needed as in Beal/beal_cyclic_jets_cp.ml).                                *)
(* Proofs. BEAL_SM_CP_LIFT_COMPLEX: the isometric extension to the           *)
(* completions is built on the calculus of Beal/pbeal_m4_cp.ml alone         *)
(* (PBEAL_M4_CP_DENSE, PBEAL_M4_CP_COMPLETE, the equality case of the        *)
(* ultrametric inequality), not on the quotient of Cauchy sequences: the     *)
(* image of x is a point that has the same distances to the images of the    *)
(* embedded algebraic numbers as x has to these numbers                      *)
(* (BEAL_SM_CP_LIFT_EXTEND_POINT), and all laws of the extension follow from *)
(* this one property (BEAL_SM_CP_LIFT_EXTEND, stated for any isometric       *)
(* endomorphism of the algebraic numbers). BEAL_SM_CP_LIFT_MEM_RANGE: the    *)
(* algebraic closure of the image of an algebraically closed field is the    *)
(* image (ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION);         *)
(* BEAL_SM_CP_LIFT_MAP_ALG and _MEM_RANGE do not use the characteristics.    *)
(* In BEAL_SM_CP_LIFT_EXISTS_SPEC the datum that the laboratory i induces    *)
(* on the algebraic numbers is built with BEAL_PLACE_ABS_COMPOSE,            *)
(* BEAL_GAUSS_POW_ABS_ULTRA and BEAL_PLACE_ABS_EMB_OF_ABV.                   *)
(* Lemmas: BEAL_SM_CP_LIFT_ISOM_SUB, _EXTEND_POINT, _EXTEND (above), with    *)
(* the ultrametric estimates in the completion that their proofs share:      *)
(* BEAL_SM_CP_LIFT_NEAR_STRICT (a point nearer to x than a is as far from a  *)
(* as x), BEAL_SM_CP_LIFT_NEAR, _NEAR_ADD, _NEAR_MUL (two points near a      *)
(* third are near each other; sums and products of nearby points are near);  *)
(* BEAL_SM_CP_LIFT_FIELD_MONO (a homomorphism of fields is injective),       *)
(* BEAL_SM_CP_LIFT_ALG_PRIME (algebraic over the prime field of the domain   *)
(* through a homomorphism = algebraic over the prime field of the target),   *)
(* BEAL_SM_CP_LIFT_RPOW_INV, _RPOW_LE (powers with exponents t and inv t).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/beal_scaled_model.ml";;
needs "Beal/beal_lib_place_abs.ml";;
needs "Beal/beal_gauss_price_at.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two embeddings at a place.                                                *)
(* ------------------------------------------------------------------------- *)

(* the conjugacy of two embeddings at v *)
let BEAL_SM_CP_LIFT_ALG_CL = prove
 (`!(k:K ring) v e f e' f'.
        beal_place_abs_emb k v e f /\ beal_place_abs_emb k v e' f'
        ==> ?s. ring_homomorphism (algebraic_numbers,algebraic_numbers) s /\
                (!x. x IN ring_carrier algebraic_numbers
                     ==> f' (s x) = f x) /\
                (!x. x IN ring_carrier k ==> s (e x) = e' x)`,
  ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_CONJUGATE]);;

(* an isometric endomorphism of the algebraic numbers and the distances of   *)
(* embedded points                                                           *)
let BEAL_SM_CP_LIFT_ISOM_SUB = prove
 (`!p f f' s0 t u.
        prime p /\ pbeal_pabs p f /\ pbeal_pabs p f' /\
        ring_homomorphism (algebraic_numbers,algebraic_numbers) s0 /\
        (!t. t IN ring_carrier algebraic_numbers ==> f' (s0 t) = f t) /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers
        ==> pbeal_cnorm f'
              (ring_sub (pbeal_cp f') (pbeal_cemb f' (s0 t))
                                      (pbeal_cemb f' (s0 u))) =
            pbeal_cnorm f
              (ring_sub (pbeal_cp f) (pbeal_cemb f t) (pbeal_cemb f u))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `t - u IN ring_carrier algebraic_numbers /\
    (s0:complex->complex) t - s0 u = s0 (t - u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; ALGEBRAIC_NUMBERS_ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(SPEC `p:num` PBEAL_M4_CP_CEMB_SUB);
    RING_HOMOMORPHISM_IN_CARRIER; SPEC `p:num` PBEAL_M4_CP_CEMB_NORM]);;

(* a point of the completion nearer to x than a is as far from a as x is *)
let BEAL_SM_CP_LIFT_NEAR_STRICT = prove
 (`!p f x y a.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
        a IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <
        pbeal_cnorm f (ring_sub (pbeal_cp f) x a)
        ==> pbeal_cnorm f (ring_sub (pbeal_cp f) y a) =
            pbeal_cnorm f (ring_sub (pbeal_cp f) x a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) y a =
    ring_sub (pbeal_cp f) (ring_sub (pbeal_cp f) x a)
                          (ring_sub (pbeal_cp f) x y)`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_SUB_STRICT; RING_SUB]);;

(* the image of a point of the completion under the isometric extension:    *)
(* a point with the same distances to the images of the embedded points      *)
let BEAL_SM_CP_LIFT_EXTEND_POINT = prove
 (`!p f f' s0 x.
        prime p /\ pbeal_pabs p f /\ pbeal_pabs p f' /\
        ring_homomorphism (algebraic_numbers,algebraic_numbers) s0 /\
        (!t. t IN ring_carrier algebraic_numbers ==> f' (s0 t) = f t) /\
        x IN ring_carrier (pbeal_cp f)
        ==> ?l. l IN ring_carrier (pbeal_cp f') /\
                !t. t IN ring_carrier algebraic_numbers
                    ==> pbeal_cnorm f'
                          (ring_sub (pbeal_cp f') l (pbeal_cemb f' (s0 t))) =
                        pbeal_cnorm f
                          (ring_sub (pbeal_cp f) x (pbeal_cemb f t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!t. t IN ring_carrier algebraic_numbers
         ==> pbeal_cemb f t IN ring_carrier (pbeal_cp f)) /\
    (!t. t IN ring_carrier algebraic_numbers
         ==> pbeal_cemb f' ((s0:complex->complex) t) IN
             ring_carrier (pbeal_cp f'))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_CP_CEMB_IN; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
  ASM_CASES_TAC
   `?u. u IN ring_carrier algebraic_numbers /\ x = pbeal_cemb f u`
  THENL
   [ASM_SMT_TAC[BEAL_SM_CP_LIFT_ISOM_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier algebraic_numbers
        ==> &0 < pbeal_cnorm f (ring_sub (pbeal_cp f) x (pbeal_cemb f t))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_NORM_POS_LT; RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?aa:num->complex.
        !n. aa n IN ring_carrier algebraic_numbers /\
            pbeal_cnorm f (ring_sub (pbeal_cp f) x (pbeal_cemb f (aa n))) <
            inv(&2) pow n`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[PBEAL_M4_CP_DENSE; REAL_POW_LT];
    REWRITE_TAC[FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `aa:num->complex` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`p:num`; `f':complex->real`;
    `\n:num. pbeal_cemb f' ((s0:complex->complex) (aa n))`]
   PBEAL_M4_CP_COMPLETE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`inv(&2)`; `e:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_SM_CP_LIFT_ISOM_SUB] THEN
    SUBGOAL_THEN
     `ring_sub (pbeal_cp f) (pbeal_cemb f (aa (m:num)))
                            (pbeal_cemb f (aa (n:num))) =
      ring_sub (pbeal_cp f) (ring_sub (pbeal_cp f) x (pbeal_cemb f (aa n)))
                            (ring_sub (pbeal_cp f) x (pbeal_cemb f (aa m)))`
    SUBST1_TAC THENL
     [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_M4_CP_SUB_BOUND_LT THEN ASM_SMT_TAC[RING_SUB;
      REAL_POW_MONO_INV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:cp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:cp` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `pbeal_cnorm f (ring_sub (pbeal_cp f) x (pbeal_cemb f t))`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  MP_TAC(SPECL
   [`inv(&2)`; `pbeal_cnorm f (ring_sub (pbeal_cp f) x (pbeal_cemb f t))`]
   REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M2:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M1 + M2:num`) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `pbeal_cnorm f (ring_sub (pbeal_cp f) x (pbeal_cemb f (aa (M1 + M2:num)))) <
    pbeal_cnorm f (ring_sub (pbeal_cp f) x (pbeal_cemb f t))`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `inv(&2) pow (M1 + M2)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&2) pow M2` THEN
    ASM_SMT_TAC[REAL_POW_MONO_INV; LE_ADDR];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `x:cp`; `pbeal_cemb f (aa (M1 + M2:num))`;
    `pbeal_cemb f t`] BEAL_SM_CP_LIFT_NEAR_STRICT) THEN
  ASM_SMT_TAC[BEAL_SM_CP_LIFT_NEAR_STRICT; BEAL_SM_CP_LIFT_ISOM_SUB]);;

(* two points of the completion within e of a third are within e of each     *)
(* other; sums and products of nearby points are near                        *)
let BEAL_SM_CP_LIFT_NEAR = prove
 (`!p f x y a e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
        a IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x a) <= e /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) y a) <= e
        ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) x y =
    ring_sub (pbeal_cp f) (ring_sub (pbeal_cp f) x a)
                          (ring_sub (pbeal_cp f) y a)`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_SUB_BOUND; RING_SUB]);;

let BEAL_SM_CP_LIFT_NEAR_ADD = prove
 (`!p f x y a b e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
        a IN ring_carrier (pbeal_cp f) /\ b IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x a) <= e /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) y b) <= e
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f) (ring_add (pbeal_cp f) x y)
                                     (ring_add (pbeal_cp f) a b)) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) (ring_add (pbeal_cp f) x y)
                          (ring_add (pbeal_cp f) a b) =
    ring_add (pbeal_cp f) (ring_sub (pbeal_cp f) x a)
                          (ring_sub (pbeal_cp f) y b)`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_ADD_BOUND; RING_SUB]);;

let BEAL_SM_CP_LIFT_NEAR_MUL = prove
 (`!p f x y a b B e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
        a IN ring_carrier (pbeal_cp f) /\ b IN ring_carrier (pbeal_cp f) /\
        &1 <= B /\ e <= &1 /\
        pbeal_cnorm f x <= B /\ pbeal_cnorm f y <= B /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x a) <= e / B /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) y b) <= e / B
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f) (ring_mul (pbeal_cp f) x y)
                                     (ring_mul (pbeal_cp f) a b)) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `e / B <= B /\ e / B * B = e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_RMUL; REAL_LE_LDIV_EQ; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_cnorm f a <= B` ASSUME_TAC THENL
   [SUBGOAL_THEN `a = ring_sub (pbeal_cp f) x (ring_sub (pbeal_cp f) x a)`
    SUBST1_TAC THENL
     [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_M4_CP_SUB_BOUND THEN ASM_SMT_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) (ring_mul (pbeal_cp f) x y)
                          (ring_mul (pbeal_cp f) a b) =
    ring_add (pbeal_cp f)
      (ring_mul (pbeal_cp f) (ring_sub (pbeal_cp f) x a) y)
      (ring_mul (pbeal_cp f) a (ring_sub (pbeal_cp f) y b))`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND THEN ASM_SMT_TAC[RING_SUB; RING_MUL;
    PBEAL_M4_CP_MUL_BOUND]);;

(* the isometric extension of an isometric endomorphism of the algebraic     *)
(* numbers to the completions                                                *)
let BEAL_SM_CP_LIFT_EXTEND = prove
 (`!p f f' s0.
        prime p /\ pbeal_pabs p f /\ pbeal_pabs p f' /\
        ring_homomorphism (algebraic_numbers,algebraic_numbers) s0 /\
        (!t. t IN ring_carrier algebraic_numbers ==> f' (s0 t) = f t)
        ==> ?s. ring_homomorphism (pbeal_cp f,pbeal_cp f') s /\
                (!x. x IN ring_carrier (pbeal_cp f)
                     ==> pbeal_cnorm f' (s x) = pbeal_cnorm f x) /\
                (!t. t IN ring_carrier algebraic_numbers
                     ==> s (pbeal_cemb f t) = pbeal_cemb f' (s0 t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `x:cp` (SPEC_ALL BEAL_SM_CP_LIFT_EXTEND_POINT)) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s:cp->cp` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sk") o REWRITE_RULE
   [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM;
    IMP_IMP; RIGHT_IMP_FORALL_THM]) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier algebraic_numbers
        ==> (s0:complex->complex) t IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN ring_carrier algebraic_numbers
         ==> pbeal_cemb f t IN ring_carrier (pbeal_cp f)) /\
    (!t. t IN ring_carrier algebraic_numbers
         ==> pbeal_cemb f' ((s0:complex->complex) t) IN
             ring_carrier (pbeal_cp f'))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_CP_CEMB_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier algebraic_numbers
        ==> (s:cp->cp) (pbeal_cemb f t) = pbeal_cemb f' (s0 t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB_REFL; PBEAL_M4_CP_NORM_EQ_0;
     RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (pbeal_cp f)
        ==> pbeal_cnorm f' ((s:cp->cp) x) = pbeal_cnorm f x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED; RING_HOMOMORPHISM_0; ALGEBRAIC_NUMBERS;
     PBEAL_M4_CP_CEMB_0; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. &0 < inv(&p pow k) /\ inv(&p pow k) <= &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; PRIME_IMP_NZ; REAL_INV_LE_1; REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f)
          ==> (s:cp->cp) (ring_add (pbeal_cp f) x y) =
              ring_add (pbeal_cp f') (s x) (s y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PBEAL_M4_CP_SMALL_EQ THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `f':complex->real`] THEN
    ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `k:num` THEN
    MAP_EVERY (fun (x,t) ->
      MP_TAC(SPECL [`p:num`; `f:complex->real`; x; `inv(&p pow k)`]
        PBEAL_M4_CP_DENSE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN t STRIP_ASSUME_TAC))
     [`x:cp`,`t1:complex`; `y:cp`,`t2:complex`] THEN
    MATCH_MP_TAC BEAL_SM_CP_LIFT_NEAR THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `pbeal_cemb f' ((s0:complex->complex) (t1 + t2))`] THEN
    ASM_SIMP_TAC[RING_ADD; ALGEBRAIC_NUMBERS_CLOSED] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t1:complex`; `t2:complex`] o
      MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[ALGEBRAIC_NUMBERS; PBEAL_M4_CP_CEMB_ADD;
      BEAL_SM_CP_LIFT_NEAR_ADD; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f)
          ==> (s:cp->cp) (ring_mul (pbeal_cp f) x y) =
              ring_mul (pbeal_cp f') (s x) (s y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PBEAL_M4_CP_SMALL_EQ THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `f':complex->real`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `?B. &0 < B /\ &1 <= B /\ pbeal_cnorm f x <= B /\ pbeal_cnorm f y <= B`
     (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)
    THENL
     [EXISTS_TAC `max (&1) (max (pbeal_cnorm f x) (pbeal_cnorm f y))` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun (x,t) ->
      MP_TAC(SPECL [`p:num`; `f:complex->real`; x; `inv(&p pow k) / B`]
        PBEAL_M4_CP_DENSE) THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN
      DISCH_THEN(X_CHOOSE_THEN t STRIP_ASSUME_TAC))
     [`x:cp`,`t1:complex`; `y:cp`,`t2:complex`] THEN
    MATCH_MP_TAC BEAL_SM_CP_LIFT_NEAR THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `pbeal_cemb f' ((s0:complex->complex) (t1 * t2))`] THEN
    ASM_SIMP_TAC[RING_MUL; ALGEBRAIC_NUMBERS_CLOSED] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t1:complex`; `t2:complex`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[ALGEBRAIC_NUMBERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SPEC `p:num` PBEAL_M4_CP_CEMB_MUL] THEN
    CONJ_TAC THEN MATCH_MP_TAC BEAL_SM_CP_LIFT_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `B:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[PBEAL_M4_CP_CEMB_1; ALGEBRAIC_NUMBERS_CLOSED; RING_HOMOMORPHISM_1;
    ALGEBRAIC_NUMBERS]);;

(* the isometric extension of the conjugacy to C_p *)
let BEAL_SM_CP_LIFT_COMPLEX = prove
 (`!(k:K ring) v e f e' f'.
        beal_place_abs_emb k v e f /\ beal_place_abs_emb k v e' f'
        ==> ?s. ring_homomorphism (pbeal_cp f,pbeal_cp f') s /\
                (!x. x IN ring_carrier (pbeal_cp f)
                     ==> pbeal_cnorm f' (s x) = pbeal_cnorm f x) /\
                (!x. x IN ring_carrier k
                     ==> s (pbeal_cemb f (e x)) = pbeal_cemb f' (e' x))`,
  ASM_SMT_TAC[BEAL_SM_CP_LIFT_ALG_CL; BEAL_SM_CP_LIFT_EXTEND; BEAL_PABS;
    BEAL_PLACE_ABS_EMB_PABS; BEAL_PLACE_ABS_EMB_ALGEBRAIC]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic elements and algebraically closed fields.                       *)
(* ------------------------------------------------------------------------- *)

(* a homomorphism of fields is injective *)
let BEAL_SM_CP_LIFT_FIELD_MONO = prove
 (`!(ka:A ring) (kb:B ring) g.
        field ka /\ field kb /\ ring_homomorphism (ka,kb) g
        ==> ring_monomorphism (ka,kb) g`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1;
    field]);;

(* algebraic over the prime field of the domain, through a homomorphism, is  *)
(* algebraic over the prime field of the target                              *)
let BEAL_SM_CP_LIFT_ALG_PRIME = prove
 (`!(ka:A ring) (kb:B ring) g x.
        field ka /\ field kb /\ ring_homomorphism (ka,kb) g
        ==> (algebraic_over (subfield_generated ka {},kb) g x <=>
             algebraic_over (subfield_generated kb {},kb) I x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (subfield_generated ka {},kb) (g:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[I_O_ID; RING_MONOMORPHISM_COMPOSE;
      FIELD_EXTENSION_IMP_MONOMORPHISM; FIELD_EXTENSION_SUBFIELD_GENERATED;
        BEAL_SM_CP_LIFT_FIELD_MONO];
    ALL_TAC] THEN
  ASM_SMT_TAC[ALGEBRAIC_OVER_RANGE; PRIME_SUBFIELD_MONOMORPHIC_IMAGE;
    SUBRING_GENERATED_BY_SUBFIELD_GENERATED; BEAL_SM_CP_LIFT_FIELD_MONO]);;

let BEAL_SM_CP_LIFT_MEM_RANGE = prove
 (`!(ka:A ring) (kb:B ring) g x.
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        field kb /\ ring_char kb = 0 /\
        ring_homomorphism (ka,kb) g /\
        algebraic_over (subfield_generated kb {},kb) I x
        ==> ?y. y IN ring_carrier ka /\ g y = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field_extension (ka,kb) (g:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; BEAL_SM_CP_LIFT_FIELD_MONO]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (ka,kb) (g:A->B) x` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_FIELD_EXTENSION THEN
    ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_O_ID;
      BEAL_SM_CP_LIFT_ALG_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ka:A ring`;
    `subring_generated kb {x | algebraic_over (ka,kb) (g:A->B) x}`;
    `g:A->B`] ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION) THEN
  ASM_SIMP_TAC[ALGEBRAIC_EXTENSION_SUBRING_GENERATED_ALGEBRAIC; RING_ISOMORPHISM;
    CARRIER_SUBRING_GENERATED_SUBRING; SUBRING_OF_ALGEBRAIC_OVER] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
   `p /\ IMAGE (f:A->B) s = t /\ q
    ==> !x. x IN t ==> ?y. y IN s /\ f y = x`)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* the image of an algebraic element is algebraic *)
let BEAL_SM_CP_LIFT_MAP_ALG = prove
 (`!(ka:A ring) (kb:B ring) g x.
        field ka /\ ring_char ka = 0 /\
        field kb /\ ring_char kb = 0 /\
        ring_homomorphism (ka,kb) g /\
        algebraic_over (subfield_generated ka {},ka) I x
        ==> algebraic_over (subfield_generated kb {},kb) I (g x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_SM_CP_LIFT_ALG_PRIME] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `g:A->B`; `subfield_generated (ka:A ring) {}`; `ka:A ring`;
    `kb:B ring`; `x:A`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[I_O_ID; ALGEBRAIC_OVER_IN_CARRIER; FIELD_EXTENSION_IMP_HOMOMORPHISM;
    FIELD_EXTENSION_SUBFIELD_GENERATED; BEAL_SM_CP_LIFT_FIELD_MONO]);;

let BEAL_SM_CP_LIFT_FACTOR = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) g f.
        number_field k /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        field kb /\ ring_char kb = 0 /\
        ring_homomorphism (ka,kb) g /\ ring_homomorphism (k,kb) f
        ==> ?e. ring_homomorphism (k,ka) e /\
                !x. x IN ring_carrier k ==> g (e x) = f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_SM_CP_LIFT_FIELD_MONO) THEN
  ASM_SIMP_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> ?y. y IN ring_carrier ka /\ (g:A->B) y = (f:K->B) x`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_CP_LIFT_MEM_RANGE; BEAL_SM_CP_LIFT_MAP_ALG;
      NUMBER_FIELD_ALGEBRAIC; number_field];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:K->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; RING_ADD; RING_HOMOMORPHISM_ADD;
    RING_MUL; RING_HOMOMORPHISM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Errors in an ultrametric field, approximation.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_CP_LIFT_ADD_ERROR = prove
 (`!(kf:C ring) nf r x y x' y' z.
        field kf /\ nonarchimedean_absolute_value kf nf /\
        x IN ring_carrier kf /\ y IN ring_carrier kf /\
        x' IN ring_carrier kf /\ y' IN ring_carrier kf /\
        z IN ring_carrier kf /\
        nf (ring_sub kf x x') <= r /\ nf (ring_sub kf y y') <= r /\
        nf (ring_sub kf (ring_add kf x y) z) <= r
        ==> nf (ring_sub kf z (ring_add kf x' y')) <= r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(RING_RULE
   `ring_sub (kf:C ring) z (ring_add kf x' y') =
    ring_sub kf (ring_add kf (ring_sub kf x x') (ring_sub kf y y'))
                (ring_sub kf (ring_add kf x y) z)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `nf:C->real`;
    `ring_add kf (ring_sub kf x x') (ring_sub kf y y'):C`;
    `ring_sub kf (ring_add kf x y) z:C`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `nf:C->real`; `ring_sub kf x x':C`; `ring_sub kf y y':C`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB] THEN ASM_REAL_ARITH_TAC);;

let BEAL_SM_CP_LIFT_MUL_ERROR = prove
 (`!(kf:C ring) nf r x y x' y' z.
        field kf /\ nonarchimedean_absolute_value kf nf /\
        x IN ring_carrier kf /\ y IN ring_carrier kf /\
        x' IN ring_carrier kf /\ y' IN ring_carrier kf /\
        z IN ring_carrier kf /\
        nf (ring_sub kf x x') <= r /\ nf (ring_sub kf y y') <= r /\
        nf (ring_sub kf (ring_mul kf x y) z) <= r /\
        nf x' <= &1 /\ nf y <= &1
        ==> nf (ring_sub kf z (ring_mul kf x' y')) <= r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(RING_RULE
   `ring_sub (kf:C ring) z (ring_mul kf x' y') =
    ring_sub kf (ring_add kf (ring_mul kf (ring_sub kf x x') y)
                             (ring_mul kf x' (ring_sub kf y y')))
                (ring_sub kf (ring_mul kf x y) z)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `nf (ring_mul kf (ring_sub kf x x') y:C) <= r /\
    nf (ring_mul kf x' (ring_sub kf y y'):C) <= r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; ABSOLUTE_VALUE_POS; RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `nf:C->real`;
    `ring_add kf (ring_mul kf (ring_sub kf x x') y)
                 (ring_mul kf x' (ring_sub kf y y')):C`;
    `ring_sub kf (ring_mul kf x y) z:C`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `nf:C->real`; `ring_mul kf (ring_sub kf x x') y:C`;
    `ring_mul kf x' (ring_sub kf y y'):C`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL] THEN ASM_REAL_ARITH_TAC);;

(* approximation by the values of g (that g has dense range is written out) *)
let BEAL_SM_CP_LIFT_APPROX = prove
 (`!(ka:A ring) (kf:C ring) nf g eps x.
        field ka /\ field kf /\ nonarchimedean_absolute_value kf nf /\
        ring_homomorphism (ka,kf) g /\
        (!y d. y IN ring_carrier kf /\ &0 < d
               ==> ?a. a IN ring_carrier ka /\
                       nf (ring_sub kf y (g a)) < d) /\
        &0 < eps /\ x IN ring_carrier kf
        ==> ?y. y IN ring_carrier ka /\
                nf (ring_sub kf x (g y)) <= eps /\
                nf (g y) = nf x /\
                (!z. z IN ring_carrier ka /\ x = g z ==> y = z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier ka ==> (g:A->C) a IN ring_carrier kf`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `?z. z IN ring_carrier ka /\ x = (g:A->C) z` THENL
   [ASM_SMT_TAC[RING_SUB_REFL; ABSOLUTE_VALUE_0; BEAL_SM_CP_LIFT_FIELD_MONO;
      ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (nf:C->real) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; RING_0; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:C`; `min eps ((nf:C->real) x)`]) THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `nf:C->real`; `x:C`; `ring_sub kf x ((g:A->C) a)`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  MP_TAC(INST [`(g:A->C) a`,`y:C`]
   (RING_RULE `ring_sub (kf:C ring) x (ring_sub kf x y) = y`)) THEN
  ASM_SIMP_TAC[]);;

(* an approximate copy of C_p in the algebraic numbers measured by a second  *)
(* absolute value at the place                                               *)
let BEAL_SM_CP_LIFT_APPROX_COMPLEX = prove
 (`!(k:K ring) v e f e' f' r.
        beal_place_abs_emb k v e f /\ beal_place_abs_emb k v e' f' /\
        &0 < r
        ==> ?c:cp->complex.
                (!x. x IN ring_carrier (pbeal_cp f)
                     ==> c x IN ring_carrier algebraic_numbers) /\
                (!x. x IN ring_carrier k
                     ==> c (pbeal_cemb f (e x)) = e' x) /\
                (!x. x IN ring_carrier (pbeal_cp f)
                     ==> f' (c x) = pbeal_cnorm f x) /\
                (!x y. x IN ring_carrier (pbeal_cp f) /\
                       y IN ring_carrier (pbeal_cp f)
                       ==> f' (c (ring_add (pbeal_cp f) x y) - (c x + c y))
                           <= r) /\
                (!x y. x IN ring_carrier (pbeal_cp f) /\
                       y IN ring_carrier (pbeal_cp f) /\
                       pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
                       ==> f' (c (ring_mul (pbeal_cp f) x y) - c x * c y)
                           <= r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_CP_LIFT_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:cp->cp` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?p. prime p /\ pbeal_pabs p f /\ pbeal_pabs p f'`
   (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC)
  THENL
   [EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
    ASM_SMT_TAC[BEAL_PABS; BEAL_PLACE_ABS_EMB_PABS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f':complex->real`] PBEAL_M4_CP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (pbeal_cp f)
        ==> ?y. y IN ring_carrier algebraic_numbers /\
                pbeal_cnorm f'
                  (ring_sub (pbeal_cp f') ((s:cp->cp) x) (pbeal_cemb f' y))
                <= r /\
                pbeal_cnorm f' (pbeal_cemb f' y) = pbeal_cnorm f x /\
                (!z. z IN ring_carrier algebraic_numbers /\
                     s x = pbeal_cemb f' z
                     ==> y = z)`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_CP_LIFT_APPROX; FIELD_ALGEBRAIC_NUMBERS;
     PBEAL_M4_CP_DENSE; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:cp->complex` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_ALGEBRAIC; PBEAL_M4_CP_CEMB_IN];
    ASM_SMT_TAC[PBEAL_M4_CP_CEMB_NORM];
    ASM_SMT_TAC[RING_ADD; PBEAL_M4_CP_CEMB_ADD; PBEAL_M4_CP_CEMB_SUB;
      PBEAL_M4_CP_CEMB_NORM; ALGEBRAIC_NUMBERS_CLOSED; BEAL_SM_CP_LIFT_ADD_ERROR;
      RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_MUL; PBEAL_M4_CP_CEMB_MUL; PBEAL_M4_CP_CEMB_SUB;
      PBEAL_M4_CP_CEMB_NORM; ALGEBRAIC_NUMBERS_CLOSED; BEAL_SM_CP_LIFT_MUL_ERROR;
      RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The specification of a copy of C_p in the laboratory i at precision n.    *)
(* ------------------------------------------------------------------------- *)

(* the conditions on a copy c: algebraic values, exact on the number field,  *)
(* the absolute value, additive, and multiplicative on the unit ball, up to  *)
(* av(p)^n                                                                   *)
let beal_sm_cp_lift_spec = new_definition
 `beal_sm_cp_lift_spec (k:K ring) (v:K->bool) (e:K->complex)
                       (f:complex->real) (Z:beal_sm) (i:I) (n:num)
                       (c:cp->B) <=>
    (!x. x IN ring_carrier (pbeal_cp f)
         ==> algebraic_over
               (subfield_generated (beal_sm_ring Z) {},beal_sm_ring Z) I
               (c x)) /\
    (!x. x IN ring_carrier k ==> c (pbeal_cemb f (e x)) = beal_sm_emb Z x) /\
    (!x. x IN ring_carrier (pbeal_cp f)
         ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (c x) =
             pbeal_cnorm f x rpow (beal_sm_t Z i)) /\
    (!x y. x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f)
           ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                 (ring_sub (beal_sm_ring Z)
                    (c (ring_add (pbeal_cp f) x y))
                    (ring_add (beal_sm_ring Z) (c x) (c y))) <=
               beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                 (ring_of_num (beal_sm_ring Z)
                              (tr_arith_fin_place_res_prime k v)) pow n) /\
    (!x y. x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
           pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
           ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                 (ring_sub (beal_sm_ring Z)
                    (c (ring_mul (pbeal_cp f) x y))
                    (ring_mul (beal_sm_ring Z) (c x) (c y))) <=
               beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                 (ring_of_num (beal_sm_ring Z)
                              (tr_arith_fin_place_res_prime k v)) pow n)`;;

(* a power with exponent inv t and the power with exponent t *)
let BEAL_SM_CP_LIFT_RPOW_INV = prove
 (`!x t. &0 <= x /\ &0 < t
         ==> (x rpow inv t) rpow t = x /\ (x rpow t) rpow inv t = x`,
  ASM_SMT_TAC[RPOW_RPOW; REAL_MUL_RINV; RPOW_POW]);;

let BEAL_SM_CP_LIFT_RPOW_LE = prove
 (`!x y t. &0 <= x /\ &0 <= y /\ &0 < t /\ x rpow inv t <= y rpow inv t
           ==> x <= y`,
  ASM_SMT_TAC[RPOW_LE2; BEAL_SM_CP_LIFT_RPOW_INV; RPOW_POS_LE]);;

let BEAL_SM_CP_LIFT_EXISTS_SPEC = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> ?c. beal_sm_cp_lift_spec k v e f Z i n c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_CHAR_ZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_EMB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_T_POS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_HAS_QBAR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_ULTRA o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_AV_P_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (beal_sm_lab (Z:beal_sm) i))` THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `t = beal_sm_t (Z:beal_sm) i` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `h:complex->B`) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `algebraic_numbers`; `beal_sm_ring (Z:beal_sm)`;
    `h:complex->B`; `beal_sm_emb (Z:beal_sm)`] BEAL_SM_CP_LIFT_FACTOR) THEN
  ASM_REWRITE_TAC[TR_BASIC_QBAR] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':K->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?f':complex->real. !y. f' y = (av:B->real) (h y) rpow inv t`
   (X_CHOOSE_TAC `f':complex->real`)
  THENL
   [EXISTS_TAC `\y:complex. (av:B->real) (h y) rpow inv t` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonarchimedean_absolute_value algebraic_numbers (f':complex->real)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `f' = \y:complex. (av:B->real) (h y) rpow inv t`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`algebraic_numbers`; `beal_sm_ring (Z:beal_sm)`; `h:complex->B`;
      `beal_gauss_pow_abs (av:B->real) (inv t)`] BEAL_PLACE_ABS_COMPOSE) THEN
    ASM_SIMP_TAC[beal_gauss_pow_abs; BEAL_SM_CP_LIFT_FIELD_MONO;
      FIELD_ALGEBRAIC_NUMBERS; BEAL_GAUSS_POW_ABS_ULTRA; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_place_abs_emb (k:K ring) v e' f'` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PLACE_ABS_EMB_OF_ABV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_SM_AV_EMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[BEAL_SM_CP_LIFT_RPOW_INV; TR_ARITH_FIN_PLACE_ABV_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `e:K->complex`; `f:complex->real`;
    `e':K->complex`; `f':complex->real`;
    `((av:B->real) (ring_of_num (beal_sm_ring (Z:beal_sm)) p) pow n)
     rpow inv t`] BEAL_SM_CP_LIFT_APPROX_COMPLEX) THEN
  ASM_SIMP_TAC[RPOW_POS_LT; REAL_POW_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:cp->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x:cp. (h:complex->B) (c0 x)` THEN
  ASM_REWRITE_TAC[beal_sm_cp_lift_spec] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_CP_LIFT_MAP_ALG; TR_BASIC_QBAR;
     ALGEBRAIC_NUMBERS_PRIME_SUBFIELD; algebraic_extension];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_SM_CP_LIFT_RPOW_INV; RING_HOMOMORPHISM_IN_CARRIER;
      ABSOLUTE_VALUE_POS; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ASM_SMT_TAC[RING_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD;
      ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH; BEAL_SM_CP_LIFT_RPOW_LE;
        REAL_POW_LE];
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH; BEAL_SM_CP_LIFT_RPOW_LE;
        REAL_POW_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The copy of C_p in the lab, accurate to precision n.                      *)
(* ------------------------------------------------------------------------- *)

let beal_sm_cp = new_definition
 `beal_sm_cp (k:K ring) (v:K->bool) (e:K->complex) (f:complex->real)
             (Z:beal_sm) (i:I) (n:num) : cp->B =
    @c. beal_sm_cp_lift_spec k v e f Z i n c`;;

let BEAL_SM_CP_SPEC = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> beal_sm_cp_lift_spec k v e f Z i n (beal_sm_cp k v e f Z i n)`,
  ASM_SMT_TAC[BEAL_SM_CP_LIFT_EXISTS_SPEC; beal_sm_cp]);;

let BEAL_SM_CP_ALG = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f)
        ==> algebraic_over
              (subfield_generated (beal_sm_ring Z) {},beal_sm_ring Z) I
              (beal_sm_cp k v e f Z i n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_CP_SPEC) THEN
  ASM_SIMP_TAC[beal_sm_cp_lift_spec]);;

let BEAL_SM_CP_EMBEDDING = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier k
        ==> beal_sm_cp k v e f Z i n (pbeal_cemb f (e x)) = beal_sm_emb Z x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_CP_SPEC) THEN
  ASM_SIMP_TAC[beal_sm_cp_lift_spec]);;

let BEAL_SM_AV_CP = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f)
        ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                            (beal_sm_cp k v e f Z i n x) =
            pbeal_cnorm f x rpow (beal_sm_t Z i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_CP_SPEC) THEN
  ASM_SIMP_TAC[beal_sm_cp_lift_spec]);;

let BEAL_SM_CP_ZERO = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> beal_sm_cp k v e f Z i n (ring_0 (pbeal_cp f)) =
            ring_0 (beal_sm_ring Z)`,
  ASM_SMT_TAC[PBEAL_M4_CP_CEMB_0; BEAL_PABS; BEAL_PLACE_ABS_EMB_PABS;
    BEAL_SM_CP_EMBEDDING; RING_0; RING_HOMOMORPHISM_0; BEAL_PLACE_ABS_EMB_HOM;
    BEAL_SM_EMB; ALGEBRAIC_NUMBERS]);;

let BEAL_SM_CP_ONE = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> beal_sm_cp k v e f Z i n (ring_1 (pbeal_cp f)) =
            ring_1 (beal_sm_ring Z)`,
  ASM_SMT_TAC[PBEAL_M4_CP_CEMB_1; BEAL_PABS; BEAL_PLACE_ABS_EMB_PABS;
    BEAL_SM_CP_EMBEDDING; RING_1; RING_HOMOMORPHISM_1; BEAL_PLACE_ABS_EMB_HOM;
    BEAL_SM_EMB; ALGEBRAIC_NUMBERS]);;

let BEAL_SM_CP_MEM_O = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) i n x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
        ==> beal_sm_cp k v e f Z i n x IN beal_lm_o (beal_sm_lab Z i)`,
  ASM_SMT_TAC[BEAL_LM_MEM_O_OF_ALG; BEAL_PABS; BEAL_PLACE_ABS_EMB_PABS;
    BEAL_SM_LAB_RING; BEAL_SM_LAB; BEAL_SM_AV_CP; BEAL_SM_CP_ALG; RPOW_1_LE;
    PBEAL_M4_CP_NORM_POS; BEAL_SM_T_POS]);;

(* ------------------------------------------------------------------------- *)
(* The p-adic shadows in the stage rings.                                    *)
(* ------------------------------------------------------------------------- *)

(* The shadow: used within the closed unit ball, eventually compatible with  *)
(* the ring operations there                                                 *)
let beal_sm_sec = new_definition
 `beal_sm_sec (k:K ring) (v:K->bool) (e:K->complex) (f:complex->real)
              (Z:beal_sm) (x:cp) (z:beal_sm_iota) =
    beal_sm_red Z z (beal_sm_cp k v e f Z (FST z) (beal_lm_prec (SND z)) x)`;;

(* Typing of beal_sm_sec, for every x and every e, f *)
let BEAL_SM_SEC = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) x z.
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_sec k v e f Z x z IN ring_carrier (beal_sm_r Z z)`,
  REWRITE_TAC[beal_sm_sec] THEN MESON_TAC[BEAL_SM_RED]);;

let BEAL_SM_EVENTUALLY_CP_MEM = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
        ==> eventually
              (\z. beal_sm_cp k v e f Z (FST z) (beal_lm_prec (SND z)) x IN
                   beal_lm_s (beal_sm_lab Z (FST z)) (SND z))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_LM_EVENTUALLY_MEM_S_SEQ THEN
  ASM_SMT_TAC[BEAL_SM_LAB; BEAL_SM_CP_MEM_O]);;

let BEAL_SM_SEC_ZERO = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) z.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> beal_sm_sec k v e f Z (ring_0 (pbeal_cp f)) z =
            ring_0 (beal_sm_r Z z)`,
  ASM_SMT_TAC[beal_sm_sec; BEAL_SM_CP_ZERO; beal_sm_red; beal_sm_r;
    BEAL_SM_LAB_RING; BEAL_LM_RED_ZERO; BEAL_SM_LAB]);;

let BEAL_SM_SEC_ONE = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) z.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> beal_sm_sec k v e f Z (ring_1 (pbeal_cp f)) z =
            ring_1 (beal_sm_r Z z)`,
  ASM_SMT_TAC[beal_sm_sec; BEAL_SM_CP_ONE; beal_sm_red; beal_sm_r;
    BEAL_SM_LAB_RING; BEAL_LM_RED_ONE; BEAL_SM_LAB]);;

let BEAL_SM_SEC_EMBEDDING = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) x z.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_sm_sec k v e f Z (pbeal_cemb f (e x)) z =
            beal_sm_glob Z z x`,
  ASM_SMT_TAC[beal_sm_sec; RING_OF_INTEGERS_SUBSET; BEAL_SM_CP_EMBEDDING;
    BEAL_SM_RED_EMB]);;

let BEAL_SM_SEC_NAT_CAST = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) n z.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f
        ==> beal_sm_sec k v e f Z (ring_of_num (pbeal_cp f) n) z =
            ring_of_num (beal_sm_r Z z) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`ring_of_num (k:K ring) n`,`x:K`]
   (SPEC_ALL BEAL_SM_SEC_EMBEDDING)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[RING_OF_NUM; RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; BEAL_PLACE_ABS_EMB_HOM;
    ALGEBRAIC_NUMBERS_ARITH; PBEAL_M4_CP_CEMB_NUM; BEAL_PABS;
    BEAL_PLACE_ABS_EMB_PABS; BEAL_SM_GLOB; RING_OF_INTEGERS]);;

let BEAL_SM_SEC_ADD = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) x y.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
        ==> eventually
              (\z. beal_sm_sec k v e f Z (ring_add (pbeal_cp f) x y) z =
                   ring_add (beal_sm_r Z z)
                     (beal_sm_sec k v e f Z x z) (beal_sm_sec k v e f Z y z))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[BEAL_PABS] o
    MATCH_MP BEAL_PLACE_ABS_EMB_PABS) THEN
  MAP_EVERY (fun t -> MP_TAC(INST [t,`x:cp`]
    (SPEC_ALL BEAL_SM_EVENTUALLY_CP_MEM)))
   [`x:cp`; `y:cp`; `ring_add (pbeal_cp f) x y`] THEN
  ASM_SIMP_TAC[IMP_IMP; GSYM EVENTUALLY_AND; RING_ADD; PBEAL_M4_CP_ADD_BOUND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `j:(B)beal_lm_iota`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_sm_sec; beal_sm_red; beal_sm_r] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `j:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_RED_ADD; BEAL_LM_RED_EQ_IFF; IN_SUBRING_ADD;
               beal_lm_threshold] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_LAB_RING th]) THEN
  MP_TAC(INST [`beal_lm_prec (j:(B)beal_lm_iota)`,`n:num`]
   (SPEC_ALL BEAL_SM_CP_SPEC)) THEN
  ASM_SIMP_TAC[beal_sm_cp_lift_spec]);;

let BEAL_SM_SEC_MUL = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) x y.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f) /\ y IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
        ==> eventually
              (\z. beal_sm_sec k v e f Z (ring_mul (pbeal_cp f) x y) z =
                   ring_mul (beal_sm_r Z z)
                     (beal_sm_sec k v e f Z x z) (beal_sm_sec k v e f Z y z))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[BEAL_PABS] o
    MATCH_MP BEAL_PLACE_ABS_EMB_PABS) THEN
  MAP_EVERY (fun t -> MP_TAC(INST [t,`x:cp`]
    (SPEC_ALL BEAL_SM_EVENTUALLY_CP_MEM)))
   [`x:cp`; `y:cp`; `ring_mul (pbeal_cp f) x y`] THEN
  ASM_SIMP_TAC[IMP_IMP; GSYM EVENTUALLY_AND; RING_MUL;
    PBEAL_M4_CP_LMUL_BOUND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `j:(B)beal_lm_iota`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_sm_sec; beal_sm_red; beal_sm_r] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `j:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_RED_MUL; BEAL_LM_RED_EQ_IFF; IN_SUBRING_MUL;
               beal_lm_threshold] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_LAB_RING th]) THEN
  MP_TAC(INST [`beal_lm_prec (j:(B)beal_lm_iota)`,`n:num`]
   (SPEC_ALL BEAL_SM_CP_SPEC)) THEN
  ASM_SIMP_TAC[beal_sm_cp_lift_spec]);;

let BEAL_SM_SEC_POW = prove
 (`!(k:K ring) v kappa e f (Z:beal_sm) x n.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e f /\
        x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
        ==> eventually
              (\z. beal_sm_sec k v e f Z (ring_pow (pbeal_cp f) x n) z =
                   ring_pow (beal_sm_r Z z) (beal_sm_sec k v e f Z x z) n)
              (beal_sm_uu Z)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[BEAL_PABS] o
    MATCH_MP BEAL_PLACE_ABS_EMB_PABS) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_SM_SEC_ONE];
    ALL_TAC] THEN
  MP_TAC(INST [`ring_pow (pbeal_cp f) x n`,`y:cp`]
   (SPEC_ALL BEAL_SM_SEC_MUL)) THEN
  ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_BALL];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

type_invention_error := false;;
