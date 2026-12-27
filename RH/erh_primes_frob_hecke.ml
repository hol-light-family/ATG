(* ========================================================================= *)
(* Analytic continuation for the Frobenius prime weights                     *)
(* (ERH_PRIMES_FROB_ANALYTIC): for every g in Gal(k/Q) the prime Dirichlet   *)
(* series of erh_primes_prime_weight k g has a simple-pole meromorphic       *)
(* continuation to Re s > 1/2, whose only pole on Re s >= 1 is at 1, with    *)
(* residue 1/[k:Q]. Proof: the expansion of the Frobenius mass in Hecke      *)
(* characters (ERH_PRIMES_FROB_EXPANSION) and the residues of the Hecke      *)
(* prime series (ERH_HECKE_HAS_RESIDUES and ERH_HECKE_RESIDUE of             *)
(* RH/erh_hecke_prime.ml). There is no K = Q version of this file.           *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The field is an abstract number field k:A ring with                    *)
(*    galois_extension(subfield_generated k {},k) I (the fields inside C     *)
(*    are the case A = complex). The conclusion is                           *)
(*    erh_primes_frob_analytic k of RH/erh_primes_frob.ml.                   *)
(*  - Class field theory is not a hypothesis: it enters through              *)
(*    ERH_PRIMES_FROB_EXPANSION.                                             *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_frob.ml";;
needs "RH/erh_primes_dirichlet_api.ml";;
needs "RH/erh_primes_frob_api.ml";;
needs "RH/erh_primes_frob_expansion.ml";;
needs "RH/erh_hecke_prime.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

let ERH_PRIMES_FROB_ANALYTIC = prove
 (`!k:A ring.
        number_field k /\ galois_extension(subfield_generated k {},k) I
        ==> erh_primes_frob_analytic k`,
  REWRITE_TAC[erh_primes_frob_analytic] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_FROB_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A ring` (X_CHOOSE_THEN
    `t:((A->A)->complex)->bool` (X_CHOOSE_THEN
    `chi:((A->A)->complex)-> adele->complex`
    (X_CHOOSE_THEN `c:((A->A)->complex)->complex` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN `~(&d:real = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z:complex. Cx(inv(&d)) *
        vsum (t:((A->A)->complex)->bool)
          (\j. (c:((A->A)->complex)->complex) j *
               Cx(real_of_int(erh_hecke_res (l:A ring) (chi j) z)))` THEN
  ASM_SIMP_TAC[rh_primes_prime_analytic; ERH_PRIMES_PRIME_WEIGHT_NONNEG;
    ERH_PRIMES_PRIME_WEIGHT_LE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_CONGR_COFINITE THEN
  EXISTS_TAC
   `\p. Cx(inv(&d)) *
        vsum (t:((A->A)->complex)->bool)
          (\j. (c:((A->A)->complex)->complex) j *
               (erh_hecke_weight (l:A ring) (chi j) p *
                Cx(rh_primes_d_log p)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_MUL THEN
    MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_SUM THEN
    ASM_SMT_TAC[ERH_PRIMES_HAS_RESIDUES_MUL; ERH_HECKE_HAS_RESIDUES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; ASSUME `FINITE(t:((A->A)->complex)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[erh_primes_prime_weight; CX_MUL; CX_INV] THEN
  UNDISCH_TAC `~(&d:real = &0)` THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `Cx(inv(&d)) *
      vsum (t:((A->A)->complex)->bool)
        (\j. if z = Cx(&1) /\ erh_hecke_trivial (l:A ring) (chi j)
             then (c:((A->A)->complex)->complex) j else Cx(&0))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO;
        ERH_HECKE_RESIDUE];
      ASM_CASES_TAC `z = Cx(&1)` THEN ASM_SIMP_TAC[] THENL
       [REWRITE_TAC[complex_div; COMPLEX_MUL_LID; CX_INV; COMPLEX_MUL_RID];
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
        REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]]]);;
