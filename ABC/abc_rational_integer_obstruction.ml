(* ========================================================================= *)
(* The finite obstruction of section 2 for integer probes (the form used in  *)
(* section 4): for no scale and seed are there, for arbitrarily large T,     *)
(* three integer probe matrices at each label, with polynomially many rows   *)
(* and columns and the aspect bound, good at the heights T H i, that admit   *)
(* polynomial certificates at every target modulo arbitrarily large primes.  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement is the theorem                                            *)
(*   ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION of               *)
(*   ABC/abc_rational_transfer.ml, encoded as follows. This file has the     *)
(*   relabelling lemmas (last item).                                         *)
(* - Scales, seeds, good probes and certificates as in ABC/abc_scale.ml,     *)
(*   ABC/abc_seed.ml, ABC/abc_rational_saving.ml, ABC/abc_certificate.ml;    *)
(*   the integers modulo p are integer_mod_ring p; the maps of the integers  *)
(*   into it and into the Witt ring abc_witt_w p s (integer_mod_ring p) are  *)
(*   ring_of_int of those rings.                                             *)
(* - The rows and columns are FINITE nonempty sets rowset, colset of the     *)
(*   universal index type idx (Tensor/tr_basic.ml), as the rows and columns  *)
(*   of probe data (ABC/abc_probes.ml). The probe matrices are               *)
(*   M:num->num->idx->idx->int (label, alternative, row, column); the        *)
(*   alternatives are the l < 3 with first alternative 0, the labels the     *)
(*   i < N.                                                                  *)
(* - The arbitrarily large primes p are odd (prime p /\ ~(p = 2), the        *)
(*   convention of the Witt ring; no restriction for arbitrarily large       *)
(*   primes).                                                                *)
(* - T is Td (T is a HOL constant); the quantifiers for arbitrarily large T  *)
(*   and p are explicit. The logarithms are plain log (nonempty carriers).   *)
(* - Relabelling lemmas, used in ABC/abc_rational_assembly.ml and            *)
(*   ABC/abc_rational_transfer.ml: ABC_RATIONAL_HAS_CERT_RELABEL (rows,      *)
(*   columns and alternatives of abc_has_cert along maps injective on the    *)
(*   carriers), its row and column case ABC_RATIONAL_HAS_CERT_RELABEL_RC and *)
(*   ABC_RATIONAL_GOOD_PROBE_RELABEL.                                        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ABC/abc_rational_saving.ml";;
needs "ABC/abc_certificate.ml";;
needs "ABC/abc_seed.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_GOOD_PROBE_RELABEL = prove
 (`!(rowset:R->bool) (colset:C->bool) saving height M (fr:R->R') (fc:C->C') M'.
        (!i r c. i < 3 /\ r IN rowset /\ c IN colset
                 ==> M' i (fr r) (fc c) = M i r c) /\
        abc_rational_good_probe rowset colset saving height M
        ==> abc_rational_good_probe (IMAGE fr rowset) (IMAGE fc colset)
              saving height M'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_rational_good_probe; abc_rational_saving; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[ARITH]);;

let ABC_RATIONAL_HAS_CERT_RELABEL = prove
 (`!(k:A ring) p s (vs:V->bool) (labs:I->bool) (alts:L->bool) (rowset:R->bool)
    (colset:C->bool) z probe first target degree radius
    (fa:L->L') (fr:R->R') (fc:C->C') probe'.
        (!x y. x IN rowset /\ y IN rowset /\ fr x = fr y ==> x = y) /\
        (!x y. x IN colset /\ y IN colset /\ fc x = fc y ==> x = y) /\
        first IN alts /\ target IN labs /\
        (!i l r c. i IN labs /\ l IN alts /\ r IN rowset /\ c IN colset
                   ==> probe' i (fa l) (fr r) (fc c) = probe i l r c) /\
        abc_has_cert k p s vs labs alts rowset colset z probe first target
          degree radius
        ==> abc_has_cert k p s vs labs (IMAGE fa alts) (IMAGE fr rowset)
              (IMAGE fc colset) z probe' (fa first) target degree radius`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_has_cert] THEN STRIP_TAC THEN
  EXISTS_TAC `\c' r'. (G:C->R->(V#num->num)->A)
                        (@c. c IN colset /\ (fc:C->C') c = c')
                        (@r. r IN rowset /\ (fr:R->R') r = r')` THEN
  SUBGOAL_THEN
   `!c r. c IN colset /\ r IN rowset
          ==> (@c'. c' IN colset /\ (fc:C->C') c' = fc c) = c /\
              (@r'. r' IN rowset /\ (fr:R->R') r' = fr r) = r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l c1 c2.
        i IN labs /\ l IN alts /\ c1 IN colset /\ c2 IN colset
        ==> rmatrix_mul (abc_witt_wp k s) (IMAGE fc colset) (IMAGE fr rowset)
              (IMAGE fc colset)
              (\c' r'. (G:C->R->(V#num->num)->A)
                         (@c. c IN colset /\ (fc:C->C') c = c')
                         (@r. r IN rowset /\ (fr:R->R') r = r'))
              (rmatrix_map (poly_const k) (IMAGE fr rowset) (IMAGE fc colset)
                 (probe' (i:I) ((fa:L->L') l))) (fc c1) (fc c2) =
            rmatrix_mul (abc_witt_wp k s) colset rowset colset G
              (rmatrix_map (poly_const k) rowset colset (probe i l)) c1 c2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[rmatrix_mul; rmatrix_map; RESTRICTION] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; RESTRICTION] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `r:R` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; FUN_IN_IMAGE; RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `c:C` THEN DISCH_TAC THEN X_GEN_TAC `c':C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rmatrix_1 (abc_witt_wp (k:A ring) s:((V#num->num)->A) ring)
      (IMAGE (fc:C->C') colset) (fc c) (fc c') =
    rmatrix_1 (abc_witt_wp (k:A ring) s:((V#num->num)->A) ring) colset c c'`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(fc:C->C') c = fc c' <=> c = c'` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[rmatrix_1; RESTRICTION; FUN_IN_IMAGE];
    ASM_SIMP_TAC[]]);;

let ABC_RATIONAL_HAS_CERT_RELABEL_RC = prove
 (`!(k:A ring) p s (vs:V->bool) (labs:I->bool) (alts:L->bool) (rowset:R->bool)
    (colset:C->bool) z probe first target degree radius
    (fr:R->R') (fc:C->C') probe'.
        (!x y. x IN rowset /\ y IN rowset /\ fr x = fr y ==> x = y) /\
        (!x y. x IN colset /\ y IN colset /\ fc x = fc y ==> x = y) /\
        first IN alts /\ target IN labs /\
        (!i l r c. i IN labs /\ l IN alts /\ r IN rowset /\ c IN colset
                   ==> probe' i l (fr r) (fc c) = probe i l r c) /\
        abc_has_cert k p s vs labs alts rowset colset z probe first target
          degree radius
        ==> abc_has_cert k p s vs labs alts (IMAGE fr rowset)
              (IMAGE fc colset) z probe' first target degree radius`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `s:num`; `vs:V->bool`; `labs:I->bool`;
                 `alts:L->bool`; `rowset:R->bool`; `colset:C->bool`;
                 `z:I->V->num->A`; `probe:I->L->R->C->A`; `first:L`; `target:I`;
                 `degree:real`; `radius:real`; `I:L->L`; `fr:R->R'`; `fc:C->C'`;
                 `probe':I->L->R'->C'->A`]
    ABC_RATIONAL_HAS_CERT_RELABEL) THEN
  REWRITE_TAC[IMAGE_I; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;
