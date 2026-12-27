(* ========================================================================= *)
(* Places of a number field: finite places, infinite places, normalized      *)
(* absolute values, local degrees and weights, restriction along field       *)
(* embeddings.                                                               *)
(*                                                                           *)
(* CONVENTIONS FOR THE FILES Tensor/tr_arith_*.ml (other files follow them). *)
(*                                                                           *)
(* Number fields. A number field is a ring k:A ring with number_field k, as  *)
(* in ANT/numfield.ml: abstract and polymorphic, Q being its prime subfield  *)
(* (subfield_generated of k on the empty set), and [k:Q] the number          *)
(* extension_degree of the prime subfield and k along I.                     *)
(* A number field inside the complex numbers (a subfield of qbar inside C)   *)
(* is the instance k = subfield_generated complex_ring K for a set K of      *)
(* complex numbers with number_field k (its carrier is K when K is a         *)
(* subfield of complex_ring); see ANT/algebraic_numbers.ml, which shows that *)
(* its carrier lies in the algebraic numbers. All statements of these files  *)
(* are made for an abstract k:A ring, so they apply to these subfields of C  *)
(* with A = complex, and also to the rational numbers.                       *)
(* An embedding of number fields is a map h:A->B with                        *)
(* ring_homomorphism(k,l) h, as in ANT (for subfields K of L inside C it is  *)
(* the inclusion, h = I). Elements of k are the x with x IN ring_carrier k;  *)
(* ring operations are ring_add k, ring_mul k, ... and the integers of k     *)
(* are ring_carrier(ring_of_integers k).                                     *)
(*                                                                           *)
(* Finite places. The finite places of k are the nonzero prime ideals of     *)
(* the ring of integers,                                                     *)
(*   tr_arith_fin_place k = the P with prime_ideal (ring_of_integers k) P    *)
(*                          and P not the zero ideal,                        *)
(* so a finite place is the ideal P itself. Functions on finite places take  *)
(* k as first argument: tr_arith_fin_place_res_prime k P (the rational       *)
(* prime p below P, the characteristic of O/P), tr_arith_fin_place_e,        *)
(* tr_arith_fin_place_f (absolute ramification index and inertia degree,     *)
(* the ANT notions over Z along ring_of_int k), tr_arith_fin_place_deg =     *)
(* e f, and the normalized absolute value                                    *)
(*   tr_arith_fin_place_abv k P x = finite_place k P x rpow inv(deg)         *)
(* that extends the usual p-adic absolute value of Q (the value at p is      *)
(* 1 / p). finite_place k P is the constant of ANT/number_field_places.ml    *)
(* (the value N(P) zpow --v_P(x)).                                           *)
(*                                                                           *)
(* Infinite places. The infinite places of k are the set infinite_places k   *)
(* of the absolute values x |-> norm(g x) for the complex embeddings g of k  *)
(* (ANT/infinite_places.ml); an infinite place w is used directly as a       *)
(* function. Its multiplicity (1 for a real and 2 for a complex place) is    *)
(* the number of complex embeddings g with (\x. norm(g x)) = w, as in        *)
(* NUMBER_FIELD_PRODUCT_FORMULA_PLACES.                                      *)
(*                                                                           *)
(* Places. A place of k is an element of the sum type                        *)
(* :(A->real)+(A->bool): INL w for an infinite place w and INR P for a       *)
(* finite place P; tr_arith_place k is the set of these. So a function on    *)
(* the places is a HOL function on the sum type whose values matter on       *)
(* tr_arith_place k only. On places: tr_arith_place_abv k v (the absolute    *)
(* value), tr_arith_place_deg k v (local degree), tr_arith_place_base k v    *)
(* (the place of Q below, in :num option: NONE for infinity and SOME p for   *)
(* the prime p), tr_arith_place_is_inf v (v is infinite; without k) and      *)
(* tr_arith_place_weight k v = deg / [k:Q].                                  *)
(* A sum over the places is the HOL sum over tr_arith_place k: sum s f is 0  *)
(* when f has infinite support in s.                                         *)
(*                                                                           *)
(* Restriction. For h with ring_homomorphism(k,l) h, the restriction of a    *)
(* place w of l to k is tr_arith_place_comap k h w: a finite place Q of l    *)
(* restricts to the contraction of Q to the integers of k                    *)
(* (tr_arith_fin_place_comap k h Q), an infinite place w of l to             *)
(* x |-> w(h x) on the carrier of k, with the value norm(ARB) off the        *)
(* carrier as for every element of infinite_places k (the embeddings of      *)
(* complex_embeddings k are EXTENSIONAL).                                    *)
(*                                                                           *)
(* The finite places over a rational prime p are the set                     *)
(* tr_arith_p_place k p.                                                     *)
(*                                                                           *)
(* Values off the carriers are unspecified: every statement assumes x IN     *)
(* ring_carrier k, v IN tr_arith_place k, P IN tr_arith_fin_place k.         *)
(*                                                                           *)
(* NOTES ON THIS FILE.                                                       *)
(* - Typing facts are theorems: the residue prime is prime                   *)
(*   (TR_ARITH_FIN_PLACE_RES_PRIME); the normalized absolute values are      *)
(*   absolute values (TR_ARITH_FIN_PLACE_ABV,                                *)
(*   TR_ARITH_PLACE_ABSOLUTE_VALUE); restrictions of places are places       *)
(*   (TR_ARITH_FIN_PLACE_COMAP_IN, TR_ARITH_PLACE_COMAP_IN,                  *)
(*   TR_ARITH_P_PLACE_COMAP_IN).                                             *)
(* - The clauses of the definitions on places are restated as theorems:      *)
(*   TR_ARITH_PLACE_ABV_INF, _ABV_FIN, _DEG_INF, _DEG_FIN, _BASE_INF,        *)
(*   _BASE_FIN, _COMAP_INF, _COMAP_FIN.                                      *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 74 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ANT/number_field_places.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/abvcompletion.ml";;
needs "FLT/abvcompletioncomplete.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite places and their invariants.                                       *)
(* ------------------------------------------------------------------------- *)

let tr_arith_fin_place = new_definition
 `tr_arith_fin_place (k:A ring) =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}`;;

let tr_arith_fin_place_res_prime = new_definition
 `tr_arith_fin_place_res_prime (k:A ring) (P:A->bool) =
        ring_char(quotient_ring (ring_of_integers k) P)`;;

let tr_arith_fin_place_e = new_definition
 `tr_arith_fin_place_e (k:A ring) (P:A->bool) =
        ramification_index (integer_ring,ring_of_integers k) (ring_of_int k) P`;;

let tr_arith_fin_place_f = new_definition
 `tr_arith_fin_place_f (k:A ring) (P:A->bool) =
        residue_degree (integer_ring,ring_of_integers k) (ring_of_int k) P`;;

let tr_arith_fin_place_deg = new_definition
 `tr_arith_fin_place_deg (k:A ring) (P:A->bool) =
        tr_arith_fin_place_e k P * tr_arith_fin_place_f k P`;;

let tr_arith_fin_place_abv = new_definition
 `tr_arith_fin_place_abv (k:A ring) (P:A->bool) =
        \x. finite_place k P x rpow inv(&(tr_arith_fin_place_deg k P))`;;

let tr_arith_fin_place_comap = new_definition
 `tr_arith_fin_place_comap (k:A ring) (h:A->B) (Q:B->bool) =
        {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}`;;

let tr_arith_p_place = new_definition
 `tr_arith_p_place (k:A ring) p =
        {P | P IN tr_arith_fin_place k /\ tr_arith_fin_place_res_prime k P = p}`;;

let TR_ARITH_FIN_PLACE_FINITE_QUOTIENT = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P))`,
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; RING_OF_INTEGERS]);;

let TR_ARITH_FIN_PLACE_RES_PRIME = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> prime(tr_arith_fin_place_res_prime k P)`,
  ASM_SIMP_TAC[tr_arith_fin_place_res_prime; FINITE_INTEGRAL_DOMAIN_CHAR;
    TR_ARITH_FIN_PLACE_FINITE_QUOTIENT; tr_arith_fin_place; IN_ELIM_THM;
    INTEGRAL_DOMAIN_QUOTIENT_RING; PRIME_IMP_RING_IDEAL]);;

let TR_ARITH_FIN_PLACE_RES_PRIME_MEM = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ring_of_num k (tr_arith_fin_place_res_prime k P) IN P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `tr_arith_fin_place_res_prime k (P:A->bool)`]
    RING_OF_NUM_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_RES_PRIME; RING_OF_INTEGERS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[tr_arith_fin_place_res_prime]);;

let TR_ARITH_FIN_PLACE_INT_CAST_MEM = prove
 (`!(k:A ring) P n.
        number_field k /\ P IN tr_arith_fin_place k
        ==> (ring_of_int k n IN P <=>
             &(tr_arith_fin_place_res_prime k P) divides n)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[tr_arith_fin_place_res_prime; RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
    RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_RING_COSET;
    RING_COSET_EQ_IDEAL; RING_OF_INT; QUOTIENT_RING_0; RING_OF_INT_EQ_0]);;

let TR_ARITH_FIN_PLACE_NAT_CAST_MEM = prove
 (`!(k:A ring) P n.
        number_field k /\ P IN tr_arith_fin_place k
        ==> (ring_of_num k n IN P <=> tr_arith_fin_place_res_prime k P divides n)`,
  ASM_SMT_TAC[RING_OF_INT_OF_NUM; TR_ARITH_FIN_PLACE_INT_CAST_MEM; num_divides]);;

let TR_ARITH_FIN_PLACE_PRIME_MEM_IFF = prove
 (`!(k:A ring) P n.
        number_field k /\ P IN tr_arith_fin_place k /\ prime n
        ==> (ring_of_num k n IN P <=> tr_arith_fin_place_res_prime k P = n)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_NAT_CAST_MEM; DIVIDES_PRIME_PRIME;
    TR_ARITH_FIN_PLACE_RES_PRIME]);;

let TR_ARITH_FIN_PLACE_ABS_NORM_EQ = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ideal_norm (ring_of_integers k) P =
            tr_arith_fin_place_res_prime k P EXP tr_arith_fin_place_f k P`,
  ASM_SIMP_TAC[IDEAL_NORM_RESIDUE_DEGREE_Q; TR_ARITH_FIN_PLACE_FINITE_QUOTIENT;
    tr_arith_fin_place; IN_ELIM_THM; tr_arith_fin_place_res_prime;
    tr_arith_fin_place_f; RING_OF_INTEGERS]);;

let TR_ARITH_FIN_PLACE_E_POS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> 0 < tr_arith_fin_place_e k P`,
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; tr_arith_fin_place_e;
    ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
  MESON_TAC[NUMBER_FIELD_RAMIFICATION_INDEX_INTEGER_NONZERO]);;

let TR_ARITH_FIN_PLACE_F_POS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> 0 < tr_arith_fin_place_f k P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABS_NORM_EQ) THEN
  ASM_REWRITE_TAC[EXP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[FINITE_PLACE]);;

let TR_ARITH_FIN_PLACE_DEG_POS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> 0 < tr_arith_fin_place_deg k P`,
  SIMP_TAC[tr_arith_fin_place_deg; LT_MULT; TR_ARITH_FIN_PLACE_E_POS;
           TR_ARITH_FIN_PLACE_F_POS]);;

let TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> nonarchimedean_absolute_value k (tr_arith_fin_place_abv k P)`,
  ASM_SIMP_TAC[tr_arith_fin_place_abv; NONARCHIMEDEAN_ABSOLUTE_VALUE_RPOW;
    REAL_LT_INV_EQ; REAL_OF_NUM_LT; TR_ARITH_FIN_PLACE_DEG_POS; ETA_AX;
    tr_arith_fin_place; IN_ELIM_THM; FINITE_PLACE]);;

let TR_ARITH_FIN_PLACE_ABV = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> absolute_value k (tr_arith_fin_place_abv k P)`,
  SIMP_TAC[TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN;
           NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let TR_ARITH_FIN_PLACE_ABV_POW_DEG = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> tr_arith_fin_place_abv k P x pow tr_arith_fin_place_deg k P =
            finite_place k P x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_fin_place_abv; GSYM RPOW_POW] THEN
  SUBGOAL_THEN `&0 <= finite_place k P (x:A)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[FINITE_PLACE; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; absolute_value];
    ASM_SMT_TAC[RPOW_RPOW; TR_ARITH_FIN_PLACE_DEG_POS; REAL_MUL_LINV;
      RPOW_POW]]);;

let TR_ARITH_FIN_PLACE_COMAP_IN = prove
 (`!(k:A ring) (l:B ring) h Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        Q IN tr_arith_fin_place l
        ==> tr_arith_fin_place_comap k h Q IN tr_arith_fin_place k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`] TR_ARITH_FIN_PLACE_RES_PRIME_MEM) THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`] TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime l (Q:B->bool)` THEN
  REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  REWRITE_TAC[tr_arith_fin_place_comap; tr_arith_fin_place; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE;
      RING_HOMOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM; NOT_FORALL_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_NUM_EQ_0; number_field;
    DIVIDES_ZERO; RING_OF_NUM; RING_OF_INTEGERS; PRIME_0]);;

let TR_ARITH_FIN_PLACE_MEM_COMAP_AS_IDEAL = prove
 (`!(k:A ring) (h:A->B) Q x.
        x IN tr_arith_fin_place_comap k h Q <=>
        x IN ring_carrier(ring_of_integers k) /\ h x IN Q`,
  REWRITE_TAC[tr_arith_fin_place_comap; IN_ELIM_THM]);;

let TR_ARITH_FIN_PLACE_RES_PRIME_COMAP = prove
 (`!(k:A ring) (l:B ring) h Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        Q IN tr_arith_fin_place l
        ==> tr_arith_fin_place_res_prime k (tr_arith_fin_place_comap k h Q) =
            tr_arith_fin_place_res_prime l Q`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_COMAP_IN; TR_ARITH_FIN_PLACE_PRIME_MEM_IFF;
    TR_ARITH_FIN_PLACE_RES_PRIME; TR_ARITH_FIN_PLACE_MEM_COMAP_AS_IDEAL;
    RING_HOMOMORPHISM_RING_OF_NUM; TR_ARITH_FIN_PLACE_RES_PRIME_MEM; RING_OF_NUM;
    RING_OF_INTEGERS]);;

let TR_ARITH_P_PLACE_COMAP_IN = prove
 (`!(k:A ring) (l:B ring) h Q p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        Q IN tr_arith_p_place l p
        ==> tr_arith_fin_place_comap k h Q IN tr_arith_p_place k p`,
  REWRITE_TAC[tr_arith_p_place; IN_ELIM_THM] THEN
  SMT_TAC[TR_ARITH_FIN_PLACE_COMAP_IN; TR_ARITH_FIN_PLACE_RES_PRIME_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* Places: the sum type of infinite places (INL) and finite places (INR).    *)
(* ------------------------------------------------------------------------- *)

let tr_arith_place = new_definition
 `tr_arith_place (k:A ring) =
        IMAGE INL (infinite_places k) UNION IMAGE INR (tr_arith_fin_place k)`;;

let tr_arith_place_abv = define
 `(!(k:A ring) w. tr_arith_place_abv k (INL w) = w) /\
  (!(k:A ring) P. tr_arith_place_abv k (INR P) = tr_arith_fin_place_abv k P)`;;

let tr_arith_place_deg = define
 `(!(k:A ring) w. tr_arith_place_deg k (INL w) =
        CARD {g | g IN complex_embeddings k /\ (\x. norm(g x)) = w}) /\
  (!(k:A ring) P. tr_arith_place_deg k (INR P) = tr_arith_fin_place_deg k P)`;;

let tr_arith_place_base = define
 `(!(k:A ring) (w:A->real). tr_arith_place_base k (INL w) = NONE) /\
  (!(k:A ring) P. tr_arith_place_base k (INR P) =
        SOME(tr_arith_fin_place_res_prime k P))`;;

let tr_arith_place_is_inf = define
 `(!w:A->real. tr_arith_place_is_inf (INL w) <=> T) /\
  (!P:A->bool. tr_arith_place_is_inf (INR P) <=> F)`;;

let tr_arith_place_weight = new_definition
 `tr_arith_place_weight (k:A ring) v =
        (&(tr_arith_place_deg k v):real) /
        &(extension_degree (subfield_generated k {},k) I)`;;

let tr_arith_place_comap = define
 `(!(k:A ring) (h:A->B) w. tr_arith_place_comap k h (INL w) =
        INL(\x. if x IN ring_carrier k then w(h x) else norm(ARB:complex))) /\
  (!(k:A ring) (h:A->B) Q. tr_arith_place_comap k h (INR Q) =
        INR(tr_arith_fin_place_comap k h Q))`;;

let TR_ARITH_IN_PLACE = prove
 (`!(k:A ring) v.
        v IN tr_arith_place k <=>
        (?w. w IN infinite_places k /\ v = INL w) \/
        (?P. P IN tr_arith_fin_place k /\ v = INR P)`,
  REWRITE_TAC[tr_arith_place; IN_UNION; IN_IMAGE] THEN MESON_TAC[]);;

let TR_ARITH_FORALL_IN_PLACE = prove
 (`!(k:A ring) R.
        (!v. v IN tr_arith_place k ==> R v) <=>
        (!w. w IN infinite_places k ==> R (INL w)) /\
        (!P. P IN tr_arith_fin_place k ==> R (INR P))`,
  REWRITE_TAC[TR_ARITH_IN_PLACE] THEN MESON_TAC[]);;

let TR_ARITH_PLACE_ABV_INF = prove
 (`!(k:A ring) w. tr_arith_place_abv k (INL w) = w`,
  REWRITE_TAC[tr_arith_place_abv]);;

let TR_ARITH_PLACE_ABV_FIN = prove
 (`!(k:A ring) P. tr_arith_place_abv k (INR P) = tr_arith_fin_place_abv k P`,
  REWRITE_TAC[tr_arith_place_abv]);;

let TR_ARITH_PLACE_DEG_INF = prove
 (`!(k:A ring) w.
        tr_arith_place_deg k (INL w) =
        CARD {g | g IN complex_embeddings k /\ (\x. norm(g x)) = w}`,
  REWRITE_TAC[tr_arith_place_deg]);;

let TR_ARITH_PLACE_DEG_FIN = prove
 (`!(k:A ring) P. tr_arith_place_deg k (INR P) = tr_arith_fin_place_deg k P`,
  REWRITE_TAC[tr_arith_place_deg]);;

let TR_ARITH_PLACE_BASE_INF = prove
 (`!(k:A ring) (w:A->real). tr_arith_place_base k (INL w) = NONE`,
  REWRITE_TAC[tr_arith_place_base]);;

let TR_ARITH_PLACE_BASE_FIN = prove
 (`!(k:A ring) P.
        tr_arith_place_base k (INR P) = SOME(tr_arith_fin_place_res_prime k P)`,
  REWRITE_TAC[tr_arith_place_base]);;

let TR_ARITH_FIN_PLACE_PLACE_EQ = prove
 (`!(k:A ring) P.
        P IN tr_arith_fin_place k ==> INR P IN tr_arith_place k`,
  REWRITE_TAC[TR_ARITH_IN_PLACE] THEN MESON_TAC[]);;

let TR_ARITH_PLACE_INF_IN = prove
 (`!(k:A ring) w.
        w IN infinite_places k ==> INL w IN tr_arith_place k`,
  REWRITE_TAC[TR_ARITH_IN_PLACE] THEN MESON_TAC[]);;

let TR_ARITH_PLACE_DEG_POS = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k ==> 0 < tr_arith_place_deg k v`,
  ASM_SMT_TAC[TR_ARITH_FORALL_IN_PLACE;
    tr_arith_place_deg; TR_ARITH_FIN_PLACE_DEG_POS; INFINITE_PLACES_DEGREE]);;

let TR_ARITH_PLACE_WEIGHT_POS = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> &0 < tr_arith_place_weight k v`,
  ASM_SMT_TAC[tr_arith_place_weight; REAL_LT_DIV; TR_ARITH_PLACE_DEG_POS;
    NUMBER_FIELD_DEGREE_POS]);;

let TR_ARITH_PLACE_ABSOLUTE_VALUE = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> absolute_value k (tr_arith_place_abv k v)`,
  ASM_SMT_TAC[TR_ARITH_FORALL_IN_PLACE;
    tr_arith_place_abv; TR_ARITH_FIN_PLACE_ABV; PLACES_ABSOLUTE_VALUE;
    INFINITE_PLACES_SUBSET_PLACES]);;

let TR_ARITH_PLACE_IS_NONARCHIMEDEAN = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k /\ ~tr_arith_place_is_inf v
        ==> nonarchimedean_absolute_value k (tr_arith_place_abv k v)`,
  ASM_SMT_TAC[TR_ARITH_FORALL_IN_PLACE;
    tr_arith_place_abv; tr_arith_place_is_inf;
    TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN]);;

let TR_ARITH_INFINITE_PLACE_COMAP_IN = prove
 (`!(k:A ring) (l:B ring) h w.
        ring_homomorphism(k,l) h /\ w IN infinite_places l
        ==> (\x. if x IN ring_carrier k then w(h x) else norm(ARB:complex))
            IN infinite_places k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_COMPOSE; RESTRICTION; o_THM]);;

let TR_ARITH_PLACE_COMAP_IN = prove
 (`!(k:A ring) (l:B ring) h w.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        w IN tr_arith_place l
        ==> tr_arith_place_comap k h w IN tr_arith_place k`,
  ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_ARITH_FORALL_IN_PLACE;
    tr_arith_place_comap; TR_ARITH_FIN_PLACE_PLACE_EQ; TR_ARITH_FIN_PLACE_COMAP_IN;
    TR_ARITH_PLACE_INF_IN; TR_ARITH_INFINITE_PLACE_COMAP_IN]);;

let TR_ARITH_PLACE_COMAP_INF = prove
 (`!(k:A ring) (h:A->B) w.
        tr_arith_place_comap k h (INL w) =
        INL(\x. if x IN ring_carrier k then w(h x) else norm(ARB:complex))`,
  REWRITE_TAC[tr_arith_place_comap]);;

let TR_ARITH_PLACE_COMAP_FIN = prove
 (`!(k:A ring) (h:A->B) Q.
        tr_arith_place_comap k h (INR Q) = INR(tr_arith_fin_place_comap k h Q)`,
  REWRITE_TAC[tr_arith_place_comap]);;

let TR_ARITH_PLACE_BASE_COMAP = prove
 (`!(k:A ring) (l:B ring) h w.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        w IN tr_arith_place l
        ==> tr_arith_place_base k (tr_arith_place_comap k h w) =
            tr_arith_place_base l w`,
  ASM_SMT_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_comap; tr_arith_place_base;
    TR_ARITH_FIN_PLACE_RES_PRIME_COMAP]);;

let TR_ARITH_FINITE_PLACE_LT_1 = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier(ring_of_integers k)
        ==> (finite_place k P x < &1 <=> x IN P)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; FINITE_PLACE_0; IN_RING_IDEAL_0;
    RING_OF_INTEGERS; RING_OF_INTEGERS_SUBSET; FINITE_PLACE; REAL_ZPOW_LE_1_EQ;
    DEDEKIND_VALUATION_PRIME_IDEAL; RING_OF_INTEGERS_FRACTION_FIELD; I_THM]);;

let TR_ARITH_REAL_POW_LT_1_EQ = prove
 (`!a d. &0 <= a /\ ~(d = 0) ==> (a < &1 <=> a pow d < &1)`,
  ASM_SMT_TAC[REAL_POW_1_LT; REAL_POW_LE_1]);;

let TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier(ring_of_integers k)
        ==> (tr_arith_fin_place_abv k P x < &1 <=> x IN P)`,
  ASM_SMT_TAC[TR_ARITH_FINITE_PLACE_LT_1; RING_OF_INTEGERS_SUBSET;
    TR_ARITH_FIN_PLACE_ABV_POW_DEG; TR_ARITH_REAL_POW_LT_1_EQ; ABSOLUTE_VALUE_POS;
    TR_ARITH_FIN_PLACE_ABV; TR_ARITH_FIN_PLACE_DEG_POS]);;

let TR_ARITH_RING_OF_NUM_NONZERO = prove
 (`!(k:A ring) n.
        number_field k /\ ~(n = 0) ==> ~(ring_of_num k n = ring_0 k)`,
  ASM_SIMP_TAC[number_field; RING_OF_NUM_EQ_0; DIVIDES_ZERO]);;

let TR_ARITH_PLACE_EXISTS_ONE_LT_ABV = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> ?x. x IN ring_carrier k /\ &1 < tr_arith_place_abv k v x`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_abv] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_of_num k 2:A` THEN
    ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_RING_OF_NUM_NONZERO; PRIME_0; RING_OF_NUM; RING_OF_INTEGERS;
    TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF; NUMBER_FIELD_IMP_FIELD;
    TR_ARITH_FIN_PLACE_ABV; RING_INV; ABSOLUTE_VALUE_INV; REAL_INV_1_LT;
    ABSOLUTE_VALUE_POS_LT; TR_ARITH_FIN_PLACE_RES_PRIME;
    TR_ARITH_FIN_PLACE_RES_PRIME_MEM]);;
