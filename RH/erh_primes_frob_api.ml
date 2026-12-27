(* ========================================================================= *)
(* Elementary API for the Frobenius data of a general number field K (the    *)
(* general version of RH/rh_primes_frob_api.ml, which is the case K = Q):    *)
(* the finite places above a prime and their weights, the push of the        *)
(* weights along an embedding of number fields, bounds for erh_primes_mass   *)
(* and erh_primes_prime_weight, the residue-field Frobenius, and the         *)
(* identity Frobenius mass detecting completely split primes.                *)
(*                                                                           *)
(* Encoding (see RH/erh_primes_frob.ml and Tensor/tr_arith_place_defs.ml):   *)
(*  - A finite place is P IN tr_arith_fin_place k, with the inertia degree   *)
(*    tr_arith_fin_place_f k P; the places above p are                       *)
(*    tr_arith_p_place k p.                                                  *)
(*  - The sum over all places is sum over tr_arith_place k (the place of     *)
(*    the finite place P is INR P; tr_arith_place_base k v = SOME p says     *)
(*    that v lies above p).                                                  *)
(*  - An embedding of number fields is i:A->B with                           *)
(*    ring_homomorphism(k,l) i for the smaller field k:A ring and the        *)
(*    larger field l:B ring; the restriction to k of a finite place P of l   *)
(*    is tr_arith_fin_place_comap k i P. A complex function on the finite    *)
(*    places of k is F:(A->bool)->complex; the complex sums are vsum.        *)
(*  - The unit of the Galois group is I.                                     *)
(*  - That K is Galois over Q is                                             *)
(*    galois_extension (subfield_generated k {},k) I.                        *)
(*  - ERH_PRIMES_SPLITS_EXISTS_MAP states the existence of a ring            *)
(*    homomorphism from ring_of_integers k to integer_mod_ring p.            *)
(*  - The positivity of rh_primes_d_log does not depend on K: it is          *)
(*    RH_PRIMES_D_LOG_POS of RH/rh_primes_frob_api.ml.                       *)
(*  - ERH_PRIMES_MASS_NONNEG and ERH_PRIMES_MASS_LE_ONE hold for every p     *)
(*    (for p not prime there are no places above p): no primality            *)
(*    hypothesis.                                                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/nf_decomposition.ml";;
needs "RH/rh_primes_frob_api.ml";;
needs "Tensor/tr_arith_place_product.ml";;
needs "RH/erh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite places above a prime and their weights.                            *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_FINSUM_P_PLACES = prove
 (`!(k:A ring) p (F:(A->real)+(A->bool)->real).
        number_field k /\ prime p /\
        (!v. v IN tr_arith_place k /\ ~(F v = &0)
             ==> tr_arith_place_base k v = SOME p)
        ==> sum (tr_arith_place k) F =
            sum (tr_arith_p_place k p) (\P. F(INR P))`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `p:num`; `G:(A->real)+(A->bool)->real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `sum (tr_arith_place k) (G:(A->real)+(A->bool)->real) =
                sum (IMAGE INR (tr_arith_p_place k p)) G` SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_SUPERSET; TR_ARITH_MEM_P_PLACES;
     TR_ARITH_IN_PLACE; TR_ARITH_PLACE_BASE_INF;
     TR_ARITH_PLACE_BASE_FIN; IN_IMAGE];
    SIMP_TAC[SUM_IMAGE; sum_INJECTIVE; o_DEF]]);;

let ERH_PRIMES_SUM_WEIGHT_P_PLACES = prove
 (`!(k:A ring) p.
        number_field k /\ prime p
        ==> sum (tr_arith_p_place k p) (\P. tr_arith_place_weight k (INR P)) =
            &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `SOME(p:num)`] TR_ARITH_PLACE_SUM_WEIGHT_BASE) THEN
  ASM_SMT_TAC[ERH_PRIMES_FINSUM_P_PLACES; SUM_EQ; TR_ARITH_MEM_P_PLACES;
    TR_ARITH_PLACE_BASE_FIN]);;

let ERH_PRIMES_WEIGHT_FIBER = prove
 (`!(k:A ring) (l:B ring) (i:A->B) p P0.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        prime p /\ P0 IN tr_arith_p_place k p
        ==> sum {P | P IN tr_arith_p_place l p /\
                     tr_arith_fin_place_comap k i P = P0}
                (\P. tr_arith_place_weight l (INR P)) =
            tr_arith_place_weight k (INR P0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`;
                 `INR(P0:A->bool):(A->real)+(A->bool)`]
    TR_ARITH_PLACE_SUM_WEIGHT_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_PLACE_EQ; TR_ARITH_MEM_P_PLACES];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`;
     `\w:(B->real)+(B->bool).
        if tr_arith_place_comap k (i:A->B) w = INR P0
        then tr_arith_place_weight l w else &0`]
    ERH_PRIMES_FINSUM_P_PLACES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_IN_PLACE; TR_ARITH_PLACE_COMAP_INF;
     TR_ARITH_PLACE_COMAP_FIN; TR_ARITH_PLACE_BASE_FIN;
     TR_ARITH_FIN_PLACE_RES_PRIME_COMAP; TR_ARITH_MEM_P_PLACES];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUM_RESTRICT_SET; TR_ARITH_PLACE_COMAP_FIN; sum_INJECTIVE]);;

(* ------------------------------------------------------------------------- *)
(* Restricted places, weighted by normalized local degree, have the same     *)
(* distribution.                                                             *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_WEIGHT_PUSH = prove
 (`!(k:A ring) (l:B ring) (i:A->B) p (F:(A->bool)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        prime p
        ==> vsum (tr_arith_p_place l p)
                 (\P. Cx(tr_arith_place_weight l (INR P)) *
                      F(tr_arith_fin_place_comap k i P)) =
            vsum (tr_arith_p_place k p)
                 (\P. Cx(tr_arith_place_weight k (INR P)) * F P)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `i:A->B`; `p:num`;
                       `G:(A->bool)->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_arith_fin_place_comap k (i:A->B)`;
                 `\P:B->bool. Cx(tr_arith_place_weight l (INR P)) *
                              (G:(A->bool)->complex)
                                (tr_arith_fin_place_comap k (i:A->B) P)`;
                 `tr_arith_p_place (l:B ring) p`;
                 `tr_arith_p_place (k:A ring) p`] VSUM_GROUP) THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; SUBSET; FORALL_IN_IMAGE;
    TR_ARITH_P_PLACE_COMAP_IN; VSUM_COMPLEX_RMUL; FINITE_RESTRICT; VSUM_CX;
    ERH_PRIMES_WEIGHT_FIBER]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for erh_primes_mass and erh_primes_prime_weight.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_MASS_NONNEG = prove
 (`!(k:A ring) (g:A->A) p. number_field k ==> &0 <= erh_primes_mass k g p`,
  ASM_SMT_TAC[erh_primes_mass; SUM_POS_LE; ERH_PRIMES_MEM_FROB_PLACES;
    erh_primes_is_frob; TR_ARITH_PLACE_WEIGHT_POS;
    TR_ARITH_FIN_PLACE_PLACE_EQ]);;

let ERH_PRIMES_MASS_LE_ONE = prove
 (`!(k:A ring) (g:A->A) p. number_field k ==> erh_primes_mass k g p <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_primes_mass] THEN
  ASM_CASES_TAC `prime p` THENL
   [ASM_SMT_TAC[ERH_PRIMES_SUM_WEIGHT_P_PLACES; SUM_SUBSET_SIMPLE;
     TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; ERH_PRIMES_FROB_PLACES_SUBSET;
       TR_ARITH_MEM_P_PLACES; TR_ARITH_PLACE_WEIGHT_POS;
     TR_ARITH_FIN_PLACE_PLACE_EQ];
    SUBGOAL_THEN `erh_primes_frob_places k (g:A->A) p = {}` SUBST1_TAC THENL
     [ASM_SMT_TAC[ERH_PRIMES_MEM_FROB_PLACES;
       erh_primes_is_frob; TR_ARITH_FIN_PLACE_RES_PRIME];
      REWRITE_TAC[SUM_CLAUSES] THEN REAL_ARITH_TAC]]);;

let ERH_PRIMES_PRIME_WEIGHT_NONNEG = prove
 (`!(k:A ring) (g:A->A) p.
        number_field k /\ prime p ==> &0 <= erh_primes_prime_weight k g p`,
  ASM_SMT_TAC[erh_primes_prime_weight; REAL_LE_MUL; ERH_PRIMES_MASS_NONNEG;
    RH_PRIMES_D_LOG_POS]);;

let ERH_PRIMES_PRIME_WEIGHT_LE = prove
 (`!(k:A ring) (g:A->A) p.
        number_field k /\ prime p
        ==> erh_primes_prime_weight k g p <= log(&p) / &p`,
  ASM_SMT_TAC[erh_primes_prime_weight; REAL_LE_TRANS; REAL_LE_RMUL;
    ERH_PRIMES_MASS_LE_ONE; RH_PRIMES_D_LOG_POS; REAL_LT_IMP_LE;
    RH_PRIMES_PRIME_WEIGHT_LE; RH_PRIMES_PRIME_WEIGHT_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Inertia degree one iff the residue-field Frobenius is trivial.            *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_RESIDUE_FIELD_LEMMA = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ring_ideal (ring_of_integers k) P /\
            field (quotient_ring (ring_of_integers k) P) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            CARD(ring_carrier(quotient_ring (ring_of_integers k) P)) =
            tr_arith_fin_place_res_prime k P EXP tr_arith_fin_place_f k P /\
            ring_char(quotient_ring (ring_of_integers k) P) =
            tr_arith_fin_place_res_prime k P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_ARITH_FIN_PLACE_FINITE_QUOTIENT o
    CONJ (ASSUME `number_field (k:A ring)`)) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABS_NORM_EQ) THEN
  ASM_REWRITE_TAC[ideal_norm] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; tr_arith_fin_place_res_prime;
    FINITE_INTEGRAL_DOMAIN_IMP_FIELD; INTEGRAL_DOMAIN_QUOTIENT_RING]);;

let ERH_PRIMES_POW_FIXED_COSET = prove
 (`!(k:A ring) P x n.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier(ring_of_integers k)
        ==> (ring_sub k x (ring_pow k x n) IN P <=>
             ring_pow (quotient_ring (ring_of_integers k) P)
                      (ring_coset (ring_of_integers k) P x) n =
             ring_coset (ring_of_integers k) P x)`,
  ASM_SMT_TAC[ERH_PRIMES_RESIDUE_FIELD_LEMMA; RING_HOMOMORPHISM_POW;
    RING_HOMOMORPHISM_RING_COSET; RING_COSET_EQ; RING_POW;
    RING_OF_INTEGERS]);;

let ERH_PRIMES_POW_FIXED_IFF = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ((!x. x IN ring_carrier(ring_of_integers k)
                  ==> ring_sub k x
                        (ring_pow k x (tr_arith_fin_place_res_prime k P)) IN P) <=>
             tr_arith_fin_place_f k P = 1)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ERH_PRIMES_POW_FIXED_COSET] THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_RESIDUE_FIELD_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_F_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tr_arith_fin_place_f k (P:A->bool)`,`f:num`) THEN
  SPEC_TAC(`tr_arith_fin_place_res_prime k (P:A->bool)`,`p:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(ring_of_integers k)
         ==> ring_pow (quotient_ring (ring_of_integers k) P)
                      (ring_coset (ring_of_integers k) P x) p =
             ring_coset (ring_of_integers k) (P:A->bool) x) <=>
    (!y. y IN ring_carrier(quotient_ring (ring_of_integers k) P)
         ==> ring_pow (quotient_ring (ring_of_integers k) P) y p = y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC;
    ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD; FIELD_IMP_INTEGRAL_DOMAIN;
      EXP_1]] THEN
  MP_TAC(ISPECL [`ring_of_int (quotient_ring (ring_of_integers k) (P:A->bool))`;
                 `integer_mod_ring p`;
                 `quotient_ring (ring_of_integers k) (P:A->bool)`]
    FINITE_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
               CARD_INTEGER_MOD_RING; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(quotient_ring (ring_of_integers k) (P:A->bool)) =
    IMAGE (ring_of_int (quotient_ring (ring_of_integers k) P))
          (ring_carrier(integer_mod_ring p))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_LE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; LE_EXP;
    PRIME_0; PRIME_1]);;

let ERH_PRIMES_IS_FROB_ONE_IFF = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> (erh_primes_is_frob k P I <=> tr_arith_fin_place_deg k P = 1)`,
  ASM_SMT_TAC[erh_primes_is_frob; I_THM; ERH_PRIMES_POW_FIXED_IFF;
    tr_arith_fin_place_deg; MULT_EQ_1]);;

(* ------------------------------------------------------------------------- *)
(* At a completely split prime the integers map onto the prime field.        *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_SPLITS_EXISTS_MAP = prove
 (`!(k:A ring) p.
        number_field k /\ erh_primes_splits k p
        ==> ?rho. ring_homomorphism(ring_of_integers k,integer_mod_ring p) rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_primes_splits] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_P_PLACES_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_ARITH_MEM_P_PLACES] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[tr_arith_fin_place_deg; MULT_EQ_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring (ring_of_integers k) (P:A->bool)`;
                 `integer_mod_ring p`] FINITE_FIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_SMT_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
    CARD_INTEGER_MOD_RING; ERH_PRIMES_RESIDUE_FIELD_LEMMA; EXP_1;
    RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_RING_COSET]);;

(* ------------------------------------------------------------------------- *)
(* Galois case: the degree depends only on the residue prime, and the        *)
(* identity Frobenius mass detects split primes.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_DEG_EQ_OF_RES_PRIME = prove
 (`!(k:A ring) P P'.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        P IN tr_arith_fin_place k /\ P' IN tr_arith_fin_place k /\
        tr_arith_fin_place_res_prime k P = tr_arith_fin_place_res_prime k P'
        ==> tr_arith_fin_place_deg k P = tr_arith_fin_place_deg k P'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime k (P':A->bool)` THEN
  SUBGOAL_THEN `prime p /\ ring_of_num k p IN (P:A->bool) /\
                ring_of_num k p IN (P':A->bool)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME; TR_ARITH_FIN_PLACE_RES_PRIME_MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers k) (P:A->bool) /\
                ~(P = {ring_0 k}) /\
                prime_ideal (ring_of_integers k) (P':A->bool) /\
                ~(P' = {ring_0 k})` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_arith_fin_place; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `ideal_generated (ring_of_integers (subfield_generated k {}))
                    {ring_of_num k p}:A->bool`;
                 `P:A->bool`; `P':A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; CONJUNCT2 SUBFIELD_GENERATED;
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~({x | x IN ring_carrier(ring_of_integers (subfield_generated k {})) /\
           I x IN (P:A->bool)} = {ring_0 (subfield_generated (k:A ring) {})})`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; EXTENSION; IN_ELIM_THM;
                IN_SING; I_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num k p:A`) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; IN_ELIM_THM;
                 IN_UNIV; RING_OF_NUM_EQ_0] THEN
    ASM_SMT_TAC[RING_OF_INT_OF_NUM; number_field; DIVIDES_ZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_arith_fin_place_deg] THEN BINOP_TAC THENL
   [ASM_SMT_TAC[tr_arith_fin_place_e; RAMIFICATION_INDEX_PRIME_SUBFIELD;
     PRIME_IMP_RING_IDEAL; NUMBER_FIELD_RAMIFICATION_INDEX_CONJUGATE;
       GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABS_NORM_EQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `P':A->bool`] TR_ARITH_FIN_PLACE_ABS_NORM_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `IMAGE (s:A->A) P = P'` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->A`; `P:A->bool`] NUMBER_FIELD_IDEAL_NORM_CONJUGATE) THEN
  ASM_SMT_TAC[EQ_EXP; PRIME_0; PRIME_1]);;

let ERH_PRIMES_SPLITS_IFF_DEG = prove
 (`!(k:A ring) p P.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        prime p /\ P IN tr_arith_fin_place k /\
        tr_arith_fin_place_res_prime k P = p
        ==> (erh_primes_splits k p <=> tr_arith_fin_place_deg k P = 1)`,
  ASM_SMT_TAC[erh_primes_splits; ERH_PRIMES_DEG_EQ_OF_RES_PRIME]);;

let ERH_PRIMES_MASS_ONE = prove
 (`!(k:A ring) p.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        prime p
        ==> erh_primes_mass k I p = if erh_primes_splits k p then &1 else &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_primes_mass] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[GSYM ERH_PRIMES_SUM_WEIGHT_P_PLACES] THEN
    ASM_SMT_TAC[EXTENSION; ERH_PRIMES_MEM_FROB_PLACES; TR_ARITH_MEM_P_PLACES;
      ERH_PRIMES_IS_FROB_ONE_IFF; erh_primes_splits; erh_primes_is_frob];
    SUBGOAL_THEN `erh_primes_frob_places (k:A ring) (I:A->A) p = {}` SUBST1_TAC THENL
     [ASM_SMT_TAC[ERH_PRIMES_MEM_FROB_PLACES;
       erh_primes_is_frob; ERH_PRIMES_SPLITS_IFF_DEG; ERH_PRIMES_IS_FROB_ONE_IFF];
      REWRITE_TAC[SUM_CLAUSES]]]);;
