(* ========================================================================= *)
(* Finite-order Hecke characters on the library ideles, their Euler values   *)
(* at the finite places, the degree-one places above a rational prime and    *)
(* the degree-one character sums.                                            *)
(*                                                                           *)
(* Encodings.                                                                *)
(*  - A number field is k:A ring with number_field k (the conventions of     *)
(*    Tensor/tr_arith_place_defs.ml). Its ideles are the units of adele_ring *)
(*    k (FLT/adele_ring.ml), of type                                         *)
(*      ((A->complex)->complex)#                                             *)
(*      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)                     *)
(*    (the infinite and the finite component).                               *)
(*  - A Hecke character is a function om from the idele type to complex with *)
(*      finite_order_hecke_character k om   (FLT/heckechar.ml):              *)
(*    a continuous homomorphism into C^x, 1 on principal_ideles k, of finite *)
(*    order. These are the characters of the ideles with open kernel that    *)
(*    are trivial on the principal ideles: an open kernel has finite index   *)
(*    in the idele class group, and a continuous character of finite order   *)
(*    has open kernel (C^x has no small subgroups). The values are roots of  *)
(*    unity.                                                                 *)
(*    Only the values on the ideles matter; the statements assume the typing *)
(*    finite_order_hecke_character k om (and number_field k) where they need *)
(*    it.                                                                    *)
(*  - That a character is trivial is erh_hecke_trivial k om: om is 1 at      *)
(*    every idele (the form of ARTIN_HECKE_CHARACTER_PAIR). The trivial      *)
(*    character, the product and the powers are the functions (\x. Cx(&1)),  *)
(*    the pointwise product of om1 and om2 and (\x. om x pow n).             *)
(*  - That om is unramified at P (trivial on the local units) is the library *)
(*    predicate hecke_unramified_at k om P (P a finite place, i.e. a nonzero *)
(*    prime ideal of the integers).                                          *)
(*  - The Euler value of om at P (the value at a uniformizer if unramified,  *)
(*    else 0) is erh_hecke_euler k om P, with the uniformizer idele of the   *)
(*    library (uniformizer_idele k P, the arithmetic normalization: an       *)
(*    unramified character of a Galois extension gives psi(Frobenius) there, *)
(*    see RH/erh_hecke_cft.ml).                                              *)
(*  - The norm of P is ideal_norm (ring_of_integers k) P                     *)
(*    (ANT/ideal_norm.ml), a natural number N; the real norm is its cast &N. *)
(*  - The degree-one finite places above p are the set erh_hecke_ones k p    *)
(*    (finite by ERH_HECKE_ONES_FINITE); the degree-one character sum of om  *)
(*    at p is erh_hecke_weight k om p (the vsum of the Euler values over     *)
(*    that set). The definitions take any p:num, and the set is empty for p  *)
(*    not prime.                                                             *)
(*                                                                           *)
(* The norm of a finite place as a power of its residue prime is             *)
(* TR_ARITH_FIN_PLACE_ABS_NORM_EQ (Tensor/tr_arith_place_defs.ml) and the    *)
(* bound for the number of places above p is TR_ARITH_CARD_P_PLACES_LE       *)
(* (Tensor/tr_arith_place_below.ml); they are not restated here. That the    *)
(* norm is at least 2 is ERH_HECKE_IDEAL_NORM_GE_2, and that a Hecke         *)
(* character has finitely many ramified places is                            *)
(* ERH_HECKE_FINITELY_RAMIFIED.                                              *)
(*                                                                           *)
(* Loading. The only library need is FLT/artinidele.ml: its closure          *)
(* contains FLT/heckechar.ml, FLT/heckecharartin.ml                          *)
(* (HCA_UNIFORMIZER_IDELE_VALUATION) and FLT/idelic_compositum.ml            *)
(* (LOCAL_IDELES_UNIT), and it clears type_invention_error before loading    *)
(* them. Loading FLT/heckechar.ml or FLT/cft_artin.ml at top                 *)
(* level first, with type_invention_error set, breaks                        *)
(* 100/inclusion_exclusion.ml and Library/integer.ml.                        *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "FLT/artinidele.ml";;
needs "Tensor/tr_arith_place_below.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The trivial character test.                                               *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_trivial = new_definition
 `erh_hecke_trivial (k:A ring)
     (om:adele->complex) <=>
        !x. ring_unit (adele_ring k) x ==> om x = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* Euler values at the finite places.                                        *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_euler = new_definition
 `erh_hecke_euler (k:A ring)
     (om:adele->complex)
     (P:A->bool) =
        if hecke_unramified_at k om P then om(uniformizer_idele k P)
        else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* Degree-one places above p and the character sums.                         *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_ones = new_definition
 `erh_hecke_ones (k:A ring) (p:num) =
        {P | P IN tr_arith_p_place k p /\ tr_arith_fin_place_f k P = 1}`;;

let erh_hecke_weight = new_definition
 `erh_hecke_weight (k:A ring)
     (om:adele->complex)
     (p:num) =
        vsum (erh_hecke_ones k p) (\P. erh_hecke_euler k om P)`;;

(* ------------------------------------------------------------------------- *)
(* The trivial character, products and powers.                               *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_FINITE_ORDER_ONE = prove
 (`!k:A ring. finite_order_hecke_character k (\x. Cx(&1))`,
  GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER_TRIVIAL] THEN
  EXISTS_TAC `1` THEN REWRITE_TAC[COMPLEX_POW_1; ARITH_EQ]);;

let ERH_HECKE_TRIVIAL_ONE = prove
 (`!k:A ring. erh_hecke_trivial k (\x. Cx(&1))`,
  REWRITE_TAC[erh_hecke_trivial]);;

let ERH_HECKE_FINITE_ORDER_MUL = prove
 (`!(k:A ring) om1 om2.
        finite_order_hecke_character k om1 /\
        finite_order_hecke_character k om2
        ==> finite_order_hecke_character k (\x. om1 x * om2 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[HECKE_CHARACTER_MUL] THEN EXISTS_TAC `n1 * n2:num` THEN
  ASM_SMT_TAC[MULT_EQ_0; COMPLEX_POW_MUL; COMPLEX_POW_POW; COMPLEX_POW_ONE;
    COMPLEX_MUL_LID]);;

let ERH_HECKE_FINITE_ORDER_POW = prove
 (`!(k:A ring) om m.
        finite_order_hecke_character k om
        ==> finite_order_hecke_character k (\x. om x pow m)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[complex_pow; ERH_HECKE_FINITE_ORDER_ONE; ERH_HECKE_FINITE_ORDER_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Euler values: the trivial character and powers.                           *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_EULER_ONE = prove
 (`!(k:A ring) P. erh_hecke_euler k (\x. Cx(&1)) P = Cx(&1)`,
  REWRITE_TAC[erh_hecke_euler; hecke_unramified_at; hecke_local_character]);;

let ERH_HECKE_EULER_TRIVIAL = prove
 (`!(k:A ring) om P.
        number_field k /\ erh_hecke_trivial k om /\ P IN tr_arith_fin_place k
        ==> hecke_unramified_at k om P /\ erh_hecke_euler k om P = Cx(&1)`,
  REWRITE_TAC[erh_hecke_trivial; erh_hecke_euler; tr_arith_fin_place;
              IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_unramified_at k om (P:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[hecke_unramified_at; hecke_local_character] THEN
    X_GEN_TAC `t:adic_number` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `t:adic_number`] LOCAL_IDELES_UNIT) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    ASM_SIMP_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM];
    ASM_SMT_TAC[HCA_UNIFORMIZER_IDELE_VALUATION]]);;

let ERH_HECKE_EULER_POW = prove
 (`!(k:A ring) om P n.
        hecke_unramified_at k om P
        ==> erh_hecke_euler k (\x. om x pow n) P = erh_hecke_euler k om P pow n`,
  ASM_SMT_TAC[hecke_unramified_at; hecke_local_character; COMPLEX_POW_ONE;
    erh_hecke_euler]);;

(* ------------------------------------------------------------------------- *)
(* Size of the Euler values; finitely many ramified places.                  *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_EULER_NORM = prove
 (`!(k:A ring) om P.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k
        ==> norm(erh_hecke_euler k om P) =
            if hecke_unramified_at k om P then &1 else &0`,
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[erh_hecke_euler] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_0] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  ASM_SIMP_TAC[unitary_hecke_character; UNIT_GROUP; IN_ELIM_THM;
    HCA_UNIFORMIZER_IDELE_VALUATION]);;

let ERH_HECKE_EULER_NORM_LE = prove
 (`!(k:A ring) om P.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k
        ==> norm(erh_hecke_euler k om P) <= &1`,
  ASM_SMT_TAC[ERH_HECKE_EULER_NORM]);;

let ERH_HECKE_FINITELY_RAMIFIED = prove
 (`!(k:A ring) om.
        number_field k /\ hecke_character k om
        ==> FINITE {P | P IN tr_arith_fin_place k /\
                        ~hecke_unramified_at k om P}`,
  REWRITE_TAC[hecke_character; tr_arith_fin_place; IN_ELIM_THM;
              GSYM CONJ_ASSOC] THEN
  ASM_SMT_TAC[HECKE_CHARACTER_FINITELY_RAMIFIED]);;

(* ------------------------------------------------------------------------- *)
(* Degree-one places above p; norms of finite places.                        *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_MEM_ONES = prove
 (`!(k:A ring) p P.
        P IN erh_hecke_ones k p <=>
        P IN tr_arith_fin_place k /\ tr_arith_fin_place_res_prime k P = p /\
        tr_arith_fin_place_f k P = 1`,
  REWRITE_TAC[erh_hecke_ones; IN_ELIM_THM; TR_ARITH_MEM_P_PLACES; CONJ_ASSOC]);;

let ERH_HECKE_ONES_SUBSET = prove
 (`!(k:A ring) p. erh_hecke_ones k p SUBSET tr_arith_p_place k p`,
  SIMP_TAC[erh_hecke_ones; SUBSET; IN_ELIM_THM]);;

let ERH_HECKE_ONES_FINITE = prove
 (`!(k:A ring) p. number_field k ==> FINITE(erh_hecke_ones k p)`,
  ASM_SMT_TAC[FINITE_SUBSET; ERH_HECKE_ONES_SUBSET;
    TR_ARITH_FIN_PLACE_FINITE_RES_PRIME]);;

let ERH_HECKE_IDEAL_NORM_ONES = prove
 (`!(k:A ring) p P.
        number_field k /\ P IN erh_hecke_ones k p
        ==> ideal_norm (ring_of_integers k) P = p`,
  ASM_SMT_TAC[ERH_HECKE_MEM_ONES; TR_ARITH_FIN_PLACE_ABS_NORM_EQ; EXP_1]);;

let ERH_HECKE_IDEAL_NORM_GE_2 = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> 2 <= ideal_norm (ring_of_integers k) P`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABS_NORM_EQ] THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_F_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tr_arith_fin_place_f k (P:A->bool)`,`f:num`) THEN
  SPEC_TAC(`tr_arith_fin_place_res_prime k (P:A->bool)`,`q:num`) THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  TRANS_TAC LE_TRANS `q EXP 1` THEN
  ASM_REWRITE_TAC[EXP_1; LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The character sums of the trivial character count the places.             *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_WEIGHT_ONE = prove
 (`!(k:A ring) p.
        number_field k
        ==> erh_hecke_weight k (\x. Cx(&1)) p =
            Cx(&(CARD(erh_hecke_ones k p)))`,
  ASM_SIMP_TAC[erh_hecke_weight; ERH_HECKE_EULER_ONE; VSUM_CONST;
    ERH_HECKE_ONES_FINITE; COMPLEX_CMUL; COMPLEX_MUL_RID]);;
