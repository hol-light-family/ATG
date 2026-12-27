(* ========================================================================= *)
(* Scaled models: a scaled model is a zoom laboratory with limiting          *)
(* temperature kappa at a finite place v of a number field: an arena field   *)
(* B, an outer index type I with an ultrafilter u, a local model lab i on B  *)
(* for every outer index, a scale b i tending to infinity and a temperature  *)
(* t i with b i * t i tending to kappa, such that the laboratory i measures  *)
(* the number field through an embedding emb by the absolute value of v to   *)
(* the power t i. The total index type and its ultrafilter, the stage rings, *)
(* the reduction and the reduction of the global integers.                   *)
(*                                                                           *)
(*   Z:beal_sm with beal_sm_scaled_model k v kappa Z    a scaled model       *)
(*   beal_sm_emb Z, beal_sm_u Z, beal_sm_lab Z, beal_sm_b Z, beal_sm_t Z     *)
(*                                 its components                            *)
(*   beal_sm_ring Z                the arena field                           *)
(*   :beal_sm_iota                 the total index type :I#(B)beal_lm_iota   *)
(*   beal_sm_uu Z                  the ultrafilter on the total index type   *)
(*   beal_sm_r Z z                 the stage ring                            *)
(*   beal_sm_red Z z               the reduction                             *)
(*   beal_sm_glob Z z              the reduction of the global integers      *)
(*                                                                           *)
(* Theorems.                                                                 *)
(* - The conditions and the typing facts of a scaled model, one theorem      *)
(*   each: BEAL_SM_NUMBER_FIELD, _FIN_PLACE, _RES_PRIME, _U, _LAB,           *)
(*   _LAB_RING, _FIELD, _CHAR_ZERO, _EMB, _B_POS, _T_POS, _TENDSTO_B,        *)
(*   _TENDSTO_BT, _BT_EQ, _AV_EMB, _EMB_MEM.                                 *)
(* - BEAL_SM_TUPLE and BEAL_SM_RING_UNIQUE, for those who build a scaled     *)
(*   model.                                                                  *)
(* - BEAL_SM_NONNEG (kappa is not negative).                                 *)
(* - The total ultrafilter: BEAL_SM_UU (it is an ultrafilter),               *)
(*   _EVENTUALLY_IFF, _EVENTUALLY_FST, _REALLIM_FST (a limit in the real     *)
(*   numbers of a function of the outer index alone),                        *)
(*   _COUNTABLY_INCOMPLETE.                                                  *)
(* - The stage rings: BEAL_SM_R_FINITE, BEAL_SM_RED (typing                  *)
(*   of the reduction), BEAL_SM_GLOB (a ring homomorphism from the integers  *)
(*   of k to the stage ring), BEAL_SM_RED_EMB.                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A scaled model is the tuple Z = (emb,u,lab,b,t) : beal_sm with the type *)
(*   variables K (the number field), B (the arena) and I (the outer index).  *)
(*   The number field is k:K ring with number_field k, the finite place is   *)
(*   v IN tr_arith_fin_place k (Tensor/tr_arith_place_defs.ml), the prime of *)
(*   the place is tr_arith_fin_place_res_prime k v, its absolute value is    *)
(*   tr_arith_fin_place_abv k v. k, v and kappa are arguments of the         *)
(*   validity predicate beal_sm_scaled_model k v kappa Z, which contains     *)
(*   their typing: number_field k and the place.                             *)
(* - The laboratory at i is beal_sm_lab Z i : beal_lm with                   *)
(*   beal_lm_local_model (tr_arith_fin_place_res_prime k v) (beal_sm_lab Z   *)
(*   i) (Beal/beal_local_model.ml). All laboratories live on the ONE field   *)
(*   B: every local model carries the ring of its price model, so the        *)
(*   predicate says that these rings are the same for all i: they are        *)
(*   beal_sm_ring Z, the arena field, defined as the ring of the laboratory  *)
(*   at a chosen index (BEAL_SM_LAB_RING, BEAL_SM_RING_UNIQUE). That it is a *)
(*   field of characteristic 0 then follows from the local models:           *)
(*   BEAL_SM_FIELD, BEAL_SM_CHAR_ZERO.                                       *)
(* - The embedding is beal_sm_emb Z with ring_homomorphism (k,beal_sm_ring   *)
(*   Z); it is only applied to elements of k and is not normalized outside   *)
(*   the carrier of k.                                                       *)
(* - The outer ultrafilter is a net with lib_ultrafilter; that the scale     *)
(*   tends to infinity is lib_tendsto (beal_sm_b Z) (beal_sm_u Z)            *)
(*   at_posinfinity; limits in the real numbers are --->; the power of the   *)
(*   absolute value (a real power) is rpow.                                  *)
(* - The total index type is :I#(B)beal_lm_iota, with the type abbreviation  *)
(*   beal_sm_iota for these two type variables; a total index is called z,   *)
(*   its components FST z (the outer index) and SND z (the stage).           *)
(*   beal_sm_uu Z is the tensor beal_asym_tensor                             *)
(*   (Beal/beal_asymptotic_iteration.ml) of the outer ultrafilter with       *)
(*   beal_lm_u.                                                              *)
(* - The integers of k are ring_carrier (ring_of_integers k);                *)
(*   beal_sm_glob Z z : K->idx is a ring homomorphism on ring_of_integers k  *)
(*   (BEAL_SM_GLOB), not normalized outside.                                 *)
(* - That the total ultrafilter is countably incomplete is                   *)
(*   ~beal_countable_inter_filter (beal_sm_uu Z)                             *)
(*   (Beal/beal_lib_countable.ml).                                           *)
(* - BEAL_SM_EVENTUALLY_IFF, _EVENTUALLY_FST, _REALLIM_FST                   *)
(*   hold for every tuple Z (no hypothesis): they are facts about            *)
(*   the tensor with the ultrafilter beal_lm_u.                              *)
(* - BEAL_SM_AV_EMB and BEAL_SM_RED_EMB, _EMB_MEM have the typing hypotheses *)
(*   x IN ring_carrier k and x IN ring_carrier (ring_of_integers k);         *)
(*   BEAL_SM_GLOB_IN is the typing of beal_sm_glob Z z x for such an x.      *)
(*                                                                           *)
(* Inputs: Beal/beal_asymptotic_iteration.ml (beal_asym_tensor),             *)
(* Beal/beal_local_model.ml (beal_lm, beal_lm_local_model, beal_lm_u, the    *)
(* accessors, beal_lm_red), Beal/beal_lib_countable.ml                       *)
(* (beal_countable_inter_filter); Tensor/tr_arith_place_defs.ml,             *)
(* Tensor/lib_nets.ml and ANT/numfield.ml through the prelude.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 44 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_asymptotic_iteration.ml";;
needs "Beal/beal_local_model.ml";;
needs "Beal/beal_lib_countable.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scaled models: the type, the components and the validity predicate.       *)
(* ------------------------------------------------------------------------- *)

(* The type of a scaled model: (emb, u, lab, b, t) over the number field K,  *)
(* the arena B and the outer index type I                                    *)
new_type_abbrev("beal_sm",
 `:(K->B)#(I)net#(I->beal_lm)#(I->real)#(I->real)`);;

(* The total index type *)
new_type_abbrev("beal_sm_iota",`:I#(B)beal_lm_iota`);;

let beal_sm_emb = new_definition
 `beal_sm_emb (Z:beal_sm) = FST Z`;;

let beal_sm_u = new_definition
 `beal_sm_u (Z:beal_sm) = FST(SND Z)`;;

let beal_sm_lab = new_definition
 `beal_sm_lab (Z:beal_sm) = FST(SND(SND Z))`;;

let beal_sm_b = new_definition
 `beal_sm_b (Z:beal_sm) = FST(SND(SND(SND Z)))`;;

let beal_sm_t = new_definition
 `beal_sm_t (Z:beal_sm) = SND(SND(SND(SND Z)))`;;

(* The arena field, the common ring of the price models of the laboratories *)
let beal_sm_ring = new_definition
 `beal_sm_ring (Z:beal_sm) =
    beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z (@i:I. T)))`;;

(* A scaled model at the finite place v with limiting temperature kappa *)
let beal_sm_scaled_model = new_definition
 `beal_sm_scaled_model (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm) <=>
    number_field k /\
    v IN tr_arith_fin_place k /\
    lib_ultrafilter (beal_sm_u Z) /\
    (!i. beal_lm_local_model (tr_arith_fin_place_res_prime k v)
                             (beal_sm_lab Z i)) /\
    (!i. beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i)) = beal_sm_ring Z) /\
    ring_homomorphism (k,beal_sm_ring Z) (beal_sm_emb Z) /\
    (!i. &0 < beal_sm_b Z i) /\
    (!i. &0 < beal_sm_t Z i) /\
    lib_tendsto (beal_sm_b Z) (beal_sm_u Z) at_posinfinity /\
    ((\i. beal_sm_b Z i * beal_sm_t Z i) ---> kappa) (beal_sm_u Z) /\
    (&0 < kappa ==> !i. beal_sm_b Z i * beal_sm_t Z i = kappa) /\
    (!i x. x IN ring_carrier k
           ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                               (beal_sm_emb Z x) =
               tr_arith_fin_place_abv k v x rpow (beal_sm_t Z i)) /\
    (!x i j. x IN ring_carrier (ring_of_integers k)
             ==> beal_sm_emb Z x IN beal_lm_s (beal_sm_lab Z i) j)`;;

(* The total ultrafilter: both ultrafilters in succession *)
let beal_sm_uu = new_definition
 `beal_sm_uu (Z:beal_sm) =
    beal_asym_tensor (beal_sm_u Z) (beal_lm_u:((B)beal_lm_iota)net)`;;

(* The stage finite ring *)
let beal_sm_r = new_definition
 `beal_sm_r (Z:beal_sm) (z:beal_sm_iota) =
    beal_lm_r (beal_sm_lab Z (FST z)) (SND z)`;;

let beal_sm_red = new_definition
 `beal_sm_red (Z:beal_sm) (z:beal_sm_iota) =
    beal_lm_red (beal_sm_lab Z (FST z)) (SND z)`;;

(* The global integers embedded at each stage *)
let beal_sm_glob = new_definition
 `beal_sm_glob (Z:beal_sm) (z:beal_sm_iota) (x:K) =
    beal_lm_pi (beal_sm_lab Z (FST z)) (SND z) (beal_sm_emb Z x)`;;

(* ------------------------------------------------------------------------- *)
(* The components of an explicit tuple, and the arena field of a family of   *)
(* laboratories with one ring (for the constructions).                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_TUPLE = prove
 (`!(emb:K->B) (u:(I)net) (lab:I->beal_lm) b t.
        beal_sm_emb (emb,u,lab,b,t) = emb /\
        beal_sm_u (emb,u,lab,b,t) = u /\
        beal_sm_lab (emb,u,lab,b,t) = lab /\
        beal_sm_b (emb,u,lab,b,t) = b /\
        beal_sm_t (emb,u,lab,b,t) = t`,
  REWRITE_TAC[beal_sm_emb; beal_sm_u; beal_sm_lab; beal_sm_b; beal_sm_t]);;

let BEAL_SM_RING_UNIQUE = prove
 (`!(Z:beal_sm) r.
        (!i. beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i)) = r)
        ==> beal_sm_ring Z = r`,
  SIMP_TAC[beal_sm_ring]);;

(* ------------------------------------------------------------------------- *)
(* The conditions and the typing facts of a scaled model.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_NUMBER_FIELD = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> number_field k`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_FIN_PLACE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> v IN tr_arith_fin_place k`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_RES_PRIME = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> prime (tr_arith_fin_place_res_prime k v)`,
  MESON_TAC[BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE;
            TR_ARITH_FIN_PLACE_RES_PRIME]);;

let BEAL_SM_U = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> lib_ultrafilter (beal_sm_u Z)`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_LAB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i.
        beal_sm_scaled_model k v kappa Z
        ==> beal_lm_local_model (tr_arith_fin_place_res_prime k v)
                                (beal_sm_lab Z i)`,
  SIMP_TAC[beal_sm_scaled_model]);;

(* All laboratories have the one ring beal_sm_ring Z *)
let BEAL_SM_LAB_RING = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i.
        beal_sm_scaled_model k v kappa Z
        ==> beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i)) = beal_sm_ring Z`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_FIELD = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> field (beal_sm_ring Z)`,
  MESON_TAC[BEAL_SM_LAB; BEAL_SM_LAB_RING; BEAL_LM_FIELD]);;

let BEAL_SM_CHAR_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> ring_char (beal_sm_ring Z) = 0`,
  MESON_TAC[BEAL_SM_LAB; BEAL_SM_LAB_RING; BEAL_LM_CHAR_ZERO]);;

let BEAL_SM_EMB = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism (k,beal_sm_ring Z) (beal_sm_emb Z)`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_B_POS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i.
        beal_sm_scaled_model k v kappa Z ==> &0 < beal_sm_b Z i`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_T_POS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i.
        beal_sm_scaled_model k v kappa Z ==> &0 < beal_sm_t Z i`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_TENDSTO_B = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> lib_tendsto (beal_sm_b Z) (beal_sm_u Z) at_posinfinity`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_TENDSTO_BT = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> ((\i. beal_sm_b Z i * beal_sm_t Z i) ---> kappa) (beal_sm_u Z)`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_BT_EQ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i.
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa
        ==> beal_sm_b Z i * beal_sm_t Z i = kappa`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_AV_EMB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i x.
        beal_sm_scaled_model k v kappa Z /\ x IN ring_carrier k
        ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (beal_sm_emb Z x) =
            tr_arith_fin_place_abv k v x rpow (beal_sm_t Z i)`,
  SIMP_TAC[beal_sm_scaled_model]);;

let BEAL_SM_EMB_MEM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) x i j.
        beal_sm_scaled_model k v kappa Z /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_sm_emb Z x IN beal_lm_s (beal_sm_lab Z i) j`,
  SIMP_TAC[beal_sm_scaled_model]);;

(* ------------------------------------------------------------------------- *)
(* Consequences; the total ultrafilter; the stage rings.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_NONNEG = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> &0 <= kappa`,
  ASM_SMT_TAC[REALLIM_LBOUND; BEAL_SM_TENDSTO_BT; BEAL_SM_U; lib_ultrafilter;
    ALWAYS_EVENTUALLY; REAL_LT_MUL; BEAL_SM_B_POS; BEAL_SM_T_POS]);;

(* beal_sm_uu Z is an ultrafilter on the total index type *)
let BEAL_SM_UU = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z ==> lib_ultrafilter (beal_sm_uu Z)`,
  ASM_SMT_TAC[beal_sm_uu; BEAL_ASYM_TENSOR_ULTRAFILTER; BEAL_LM_U;
    BEAL_SM_U]);;

(* Eventually along the total ultrafilter (for every tuple Z) *)
let BEAL_SM_EVENTUALLY_IFF = prove
 (`!(Z:beal_sm) P.
        eventually P (beal_sm_uu Z) <=>
        eventually (\i. eventually (\j. P (i,j)) beal_lm_u) (beal_sm_u Z)`,
  REWRITE_TAC[beal_sm_uu; BEAL_ASYM_EVENTUALLY_TENSOR]);;

(* A property of the outer index alone (for every tuple Z) *)
let BEAL_SM_EVENTUALLY_FST = prove
 (`!(Z:beal_sm) P.
        eventually (\z. P (FST z)) (beal_sm_uu Z) <=>
        eventually P (beal_sm_u Z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sm_uu] THEN
  MATCH_MP_TAC BEAL_ASYM_EVENTUALLY_FST_TENSOR THEN
  REWRITE_TAC[REWRITE_RULE[lib_ultrafilter] BEAL_LM_U]);;

(* A limit in the real numbers of a function of the outer index alone (for   *)
(* every tuple Z)                                                            *)
let BEAL_SM_REALLIM_FST = prove
 (`!(Z:beal_sm) f l.
        ((\z. f (FST z)) ---> l) (beal_sm_uu Z) <=> (f ---> l) (beal_sm_u Z)`,
  ASM_SMT_TAC[tendsto_real; BEAL_SM_EVENTUALLY_FST]);;

(* The total ultrafilter is countably incomplete: the scale tends to         *)
(* infinity along it                                                         *)
let BEAL_SM_COUNTABLY_INCOMPLETE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> ~beal_countable_inter_filter (beal_sm_uu Z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_COUNTABLE_NOT_INTER_FILTER_OF_TENDSTO_REAL THEN
  EXISTS_TAC `\z:beal_sm_iota. beal_sm_b (Z:beal_sm) (FST z)` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_UU; lib_ultrafilter]; ALL_TAC] THEN
  REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_POSINFINITY] THEN
  ASM_SMT_TAC[BEAL_SM_EVENTUALLY_FST; BEAL_COUNTABLE_TENDSTO_POSINFINITY;
    BEAL_SM_TENDSTO_B]);;

(* The stage ring is a finite ring *)
let BEAL_SM_R_FINITE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z.
        beal_sm_scaled_model k v kappa Z
        ==> FINITE (ring_carrier (beal_sm_r Z z))`,
  REWRITE_TAC[beal_sm_r] THEN MESON_TAC[BEAL_SM_LAB; BEAL_LM_FINITE]);;

(* Typing of the reduction, for every x *)
let BEAL_SM_RED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z x.
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_red Z z x IN ring_carrier (beal_sm_r Z z)`,
  REWRITE_TAC[beal_sm_r; beal_sm_red] THEN
  MESON_TAC[BEAL_SM_LAB; BEAL_LM_RED]);;

(* beal_sm_glob Z z is a ring homomorphism from the integers of k to the     *)
(* stage ring                                                                *)
let BEAL_SM_GLOB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism (ring_of_integers k,beal_sm_r Z z)
                              (beal_sm_glob Z z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sm_glob (Z:beal_sm) z =
    beal_lm_pi (beal_sm_lab Z (FST z)) (SND z) o beal_sm_emb Z`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sm_glob; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `subring_generated (beal_sm_ring (Z:beal_sm))
                      (beal_lm_s (beal_sm_lab Z (FST z)) (SND z))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING; ring_of_integers;
      RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; BEAL_SM_EMB; SUBSET;
      FORALL_IN_IMAGE; BEAL_SM_EMB_MEM];
    ASM_SMT_TAC[beal_sm_r; BEAL_LM_PI; BEAL_SM_LAB; BEAL_SM_LAB_RING]]);;

(* The stage value of an integer of k is in the stage ring *)
let BEAL_SM_GLOB_IN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z x.
        beal_sm_scaled_model k v kappa Z /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_sm_glob Z z x IN ring_carrier (beal_sm_r Z z)`,
  MESON_TAC[BEAL_SM_GLOB; RING_HOMOMORPHISM_IN_CARRIER]);;

let BEAL_SM_RED_EMB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) z x.
        beal_sm_scaled_model k v kappa Z /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_sm_red Z z (beal_sm_emb Z x) = beal_sm_glob Z z x`,
  ASM_SMT_TAC[beal_sm_red; beal_sm_glob; BEAL_LM_RED_OF_MEM;
    BEAL_SM_EMB_MEM]);;

type_invention_error := false;;
