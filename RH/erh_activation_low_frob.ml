(* ========================================================================= *)
(* Frobenius tag certificate of a sensor (general number field K): a sensor  *)
(* on a Frobenius translate of a signal supplies a tag-one certificate for   *)
(* the signal, with profile the same tent mask rescaled by the prime.        *)
(*                                                                           *)
(* General version of RH/rh_activation_low_frob.ml (K = Q: trivial Galois    *)
(* group, primes as places, integers as local integers).                     *)
(*                                                                           *)
(*   ERH_ACTIVATION_SENSORS_HAS_FROB_TAG     the tag certificate             *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_arith_place_defs.ml;                   *)
(* RH/erh_primes_frob.ml; RH/rh_activation_low_local.ml;                     *)
(* RH/rh_activation_sensor_read.ml).                                         *)
(*  - The number field K is k:A ring with number_field k, O_K is             *)
(*    ring_of_integers k; the finite place v is P, and that v has the        *)
(*    Frobenius g is erh_primes_is_frob k P g (it includes P IN              *)
(*    tr_arith_fin_place k); the Galois element g is a map A->A in           *)
(*    group_carrier (galois_group (subfield_generated k {},k) I), a          *)
(*    permutation of the type A, and the translate of z by g is the          *)
(*    function \l. g (z l).                                                  *)
(*  - The sensors S and the signal z are over O_K:                           *)
(*    rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S  *)
(*    and z in O_K on the labels. That S has a sensor with the translate     *)
(*    as its signal and the tent t is                                        *)
(*    rh_activation_sensors_has S (\l. g (z l)) t (an equality of functions  *)
(*    on idx, as in RH/rh_activation_sensor_law.ml).                         *)
(*  - The local integers at v are tr_arith_fin_place_whole k P and the map   *)
(*    into them is the identity, so the sensors over them are S itself and   *)
(*    the signal is z; the tag certificate is rh_bose_tag                    *)
(*    (tr_arith_fin_place_whole k P) (rh_activation_sensors_bose             *)
(*    (tr_arith_fin_place_whole k P) S V) p 1 (rh_signal_c                   *)
(*    (tr_arith_fin_place_whole k P) (rh_view_carrier V) z) (rh_pl_rescale   *)
(*    (rh_mask_profile (rh_activation_tent_mask t)) (&p)) with p the         *)
(*    residue prime tr_arith_fin_place_res_prime k P.                        *)
(* Internal lemmas: ERH_ACTIVATION_LOW_FROB_DVD (the Frobenius congruence    *)
(* as divisibility by p in the local integers) and                           *)
(* ERH_ACTIVATION_LOW_FROB_SIGNAL_DVD (pointwise divisibility lifted to the  *)
(* signal ring), with RH_ACTIVATION_LOW_FROB_SIGNAL_C_RESTRICTION,           *)
(* _PROD_POW and _PROD_OF_NUM of RH/rh_activation_low_frob.ml, which do      *)
(* not depend on K.                                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_local.ml";;
needs "RH/rh_activation_sensor_read.ml";;
needs "RH/rh_pressure_tag_defs.ml";;
needs "RH/erh_primes_frob.ml";;
needs "RH/rh_activation_low_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_LOW_FROB_SIGNAL_DVD = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (x:idx->A) (y:idx->A) (p:num).
        (!l. l IN Ls
             ==> x l IN ring_carrier r /\ y l IN ring_carrier r /\
                 ring_divides r (ring_of_num r p)
                   (ring_sub r (ring_pow r (x l) p) (y l)))
        ==> ring_divides (rh_signal_ring r Ls Xs)
              (ring_of_num (rh_signal_ring r Ls Xs) p)
              (ring_sub (rh_signal_ring r Ls Xs)
                 (ring_pow (rh_signal_ring r Ls Xs) (rh_signal_c r Ls x) p)
                 (rh_signal_c r Ls y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`] RH_SIGNAL_C) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. l IN Ls
        ==> ?c. c IN ring_carrier r /\
                ring_sub r (ring_pow r ((x:idx->A) l) p) (y l) =
                ring_mul r (ring_of_num r p) c`
  MP_TAC THENL
   [ASM_SMT_TAC[ring_divides];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:idx->A`) THEN
  ONCE_REWRITE_TAC[GSYM RH_ACTIVATION_LOW_FROB_SIGNAL_C_RESTRICTION] THEN
  SUBGOAL_THEN
   `RESTRICTION Ls (x:idx->A) IN ring_carrier (product_ring Ls (\l:idx. r)) /\
    RESTRICTION Ls (y:idx->A) IN ring_carrier (product_ring Ls (\l:idx. r)) /\
    RESTRICTION Ls (c:idx->A) IN ring_carrier (product_ring Ls (\l:idx. r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_NUM];
    ASM_SMT_TAC[RING_SUB; RING_POW; RING_HOMOMORPHISM_IN_CARRIER];
    EXISTS_TAC `rh_signal_c r Ls (RESTRICTION Ls (c:idx->A)):idx->(idx->num)->A` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_POW; RING_OF_NUM]) THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[ring_sub; RH_ACTIVATION_LOW_FROB_PROD_POW;
                RH_ACTIVATION_LOW_FROB_PROD_OF_NUM; PRODUCT_RING] THEN
    ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION; ring_sub]]);;

let ERH_ACTIVATION_LOW_FROB_DVD = prove
 (`!(k:A ring) (P:A->bool) (g:A->A) (x:A).
        number_field k /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        erh_primes_is_frob k P g /\
        x IN ring_carrier(ring_of_integers k)
        ==> g x IN ring_carrier(ring_of_integers k) /\
            ring_divides (tr_arith_fin_place_whole k P)
              (ring_of_num (tr_arith_fin_place_whole k P)
                           (tr_arith_fin_place_res_prime k P))
              (ring_sub (tr_arith_fin_place_whole k P)
                 (ring_pow (tr_arith_fin_place_whole k P) x
                    (tr_arith_fin_place_res_prime k P))
                 (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_primes_is_frob]) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers (k:A ring)) P` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `P IN tr_arith_fin_place (k:A ring)` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (x:A) (tr_arith_fin_place_res_prime k P) IN
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x)
      (ring_pow k x (tr_arith_fin_place_res_prime k P)) IN
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) x IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(g:A->A) x =
      ring_add (ring_of_integers k)
        (ring_sub k (g x) (ring_pow k x (tr_arith_fin_place_res_prime k P)))
        (ring_pow k x (tr_arith_fin_place_res_prime k P))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[RING_POW; GALOIS_GROUP_IN_CARRIER];
      MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_arith_fin_place_whole; RING_SUB_SUBRING_GENERATED;
    RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED] THEN
  REWRITE_TAC[GSYM tr_arith_fin_place_whole] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k (x:A) (tr_arith_fin_place_res_prime k P)) (g x) =
    ring_neg (ring_of_integers k)
      (ring_sub k (g x) (ring_pow k x (tr_arith_fin_place_res_prime k P)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RING_POW; GALOIS_GROUP_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME_DVD_WHOLE; tr_arith_fin_place_whole;
    RING_OF_NUM_SUBRING_GENERATED; IN_RING_IDEAL_NEG; RING_IDEAL_IMP_SUBSET;
      TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE;
      TR_ARITH_FIN_PLACE_RESIDUE_TO_WHOLE_EQ_ZERO;
    tr_arith_fin_place_to_whole]);;

let ERH_ACTIVATION_SENSORS_HAS_FROB_TAG = prove
 (`!(k:A ring) (P:A->bool) (g:A->A) (S:(idx,A)rh_activation_sensors)
    (z:idx->A) (t:rh_activation_tent) (V:(real^2)view).
        number_field k /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
        (!l. l IN rh_view_carrier V
             ==> z l IN ring_carrier(ring_of_integers k)) /\
        erh_primes_is_frob k P g /\
        rh_activation_sensors_has S (\l. g (z l)) t
        ==> rh_bose_tag (tr_arith_fin_place_whole k P)
              (rh_activation_sensors_bose (tr_arith_fin_place_whole k P) S V)
              (tr_arith_fin_place_res_prime k P) 1
              (rh_signal_c (tr_arith_fin_place_whole k P) (rh_view_carrier V) z)
              (rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask t))
                             (&(tr_arith_fin_place_res_prime k P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_l (rh_activation_sensors_bose (tr_arith_fin_place_whole (k:A ring) P)
                 (S:(idx,A)rh_activation_sensors) V) =
    rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_activation_sensors_bose; rh_view_mask_bose; rh_bose_masks;
                rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_empty;
                rh_bose_label];
    ALL_TAC] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_TAG_RULES))) THEN
  EXISTS_TAC `rh_signal_c (tr_arith_fin_place_whole (k:A ring) P)
                (rh_view_carrier (V:(real^2)view)) (\l. (g:A->A) (z l))
              :idx->(idx->num)->A` THEN
  EXISTS_TAC `rh_mask_profile (rh_activation_tent_mask t)` THEN
  ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS_READ; rh_activation_sensors_over;
    TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE; rh_bose_signals;
    RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; ERH_ACTIVATION_LOW_FROB_SIGNAL_DVD;
    RH_PL_RESCALE_APPLY; REAL_DIV_LMUL; PRIME_IMP_NZ; ERH_ACTIVATION_LOW_FROB_DVD;
      TR_ARITH_FIN_PLACE_RES_PRIME; erh_primes_is_frob]);;
