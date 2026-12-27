(* ========================================================================= *)
(* Frobenius Dirichlet series and the subfield zeta functions: for any       *)
(* number field k embedded into a Galois extension l of Q, summing the       *)
(* Frobenius residue functions of l over the g fixing k gives, up to the     *)
(* degree factor [k:Q], the residue function of the Dirichlet series         *)
(* detecting the degree-one primes of k. An off-line zeta zero of k is then  *)
(* a pole of one of the Frobenius series (no normal closure transfer).       *)
(* This file has no K = Q version.                                           *)
(*                                                                           *)
(* Encodings (RH/erh_primes_frob.ml, RH/erh_primes_frob_restrict.ml):        *)
(*  - The number fields are k:A ring and l:B ring; that l is Galois over Q   *)
(*    is galois_extension(subfield_generated l {},l) I; the embedding is     *)
(*    i:A->B with ring_homomorphism(k,l) i; the Galois group is finite (a    *)
(*    theorem, FINITE_GALOIS_GROUP), and the sums over g are vsum over       *)
(*    group_carrier(galois_group(subfield_generated l {},l) I).              *)
(*  - The coefficients are C:(B->B)->complex on the Galois group (values     *)
(*    off the group are irrelevant) and W:(A->bool)->complex on the finite   *)
(*    places of k.                                                           *)
(*  - For all but finitely many primes is: the set of primes p where the     *)
(*    property fails is FINITE. In the hypothesis of                         *)
(*    ERH_PRIMES_EVENTUALLY_SUM_ONES the quantifier over g is over the       *)
(*    elements of the Galois group.                                          *)
(*  - The degree-one places of k above p are erh_hecke_ones k p of           *)
(*    RH/erh_hecke_defs.ml; their number, as a complex number, is            *)
(*    Cx(&(CARD(erh_hecke_ones k p))); the mass of g at p is                 *)
(*    Cx(erh_primes_mass l g p); the degree of k over Q is                   *)
(*    Cx(&(extension_degree (subfield_generated k {},k) I)).                 *)
(*  - rh_primes_has_residues, rh_primes_prime_analytic and rh_primes_d_log   *)
(*    are those of RH/rh_primes_dirichlet.ml (they do not depend on K);      *)
(*    the weight of the series of k at p is the complex product              *)
(*    Cx(&(CARD(erh_hecke_ones k p))) * Cx(rh_primes_d_log p).               *)
(*                                                                           *)
(* Proof. ERH_PRIMES_FROB_ZETA_SUM_ONES_AT (internal): at a prime p          *)
(* unramified in k and l where the hypothesis holds, the mass sum regroups   *)
(* by the unique Frobenius of each place above p                             *)
(* (ERH_PRIMES_FROB_RESTRICT_FROB_Q), the weights push down to k             *)
(* (ERH_PRIMES_WEIGHT_PUSH), and a place of k of inertia degree one (and     *)
(* e = 1) has weight 1/[k:Q]. The exceptional primes are those of the        *)
(* hypothesis and the ramified ones (ERH_PRIMES_EVENTUALLY_UNRAMIFIED).      *)
(* ERH_PRIMES_FROB_ZETA: ERH_PRIMES_EVENTUALLY_SUM_ONES with C g the         *)
(* indicator of fixing k (ERH_PRIMES_IS_FROB_FIXES_IFF) and W = 1, then the  *)
(* linearity of rh_primes_has_residues (RH/erh_primes_dirichlet_api.ml:      *)
(* ERH_PRIMES_HAS_RESIDUES_SUM, _MUL, _CONGR_COFINITE).                      *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_frob.ml";;
needs "RH/erh_primes_dirichlet_api.ml";;
needs "RH/erh_primes_frob_restrict.ml";;
needs "RH/erh_hecke_defs.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pushing a combination of Frobenius masses down to a subfield.             *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_FROB_ZETA_SUM_ONES_AT = prove
 (`!(k:A ring) (l:B ring) (i:A->B) (C:(B->B)->complex)
    (W:(A->bool)->complex) p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        (!P. P IN tr_arith_p_place l p ==> tr_arith_fin_place_e l P = 1) /\
        (!u. u IN tr_arith_p_place k p ==> tr_arith_fin_place_e k u = 1) /\
        (!P g. P IN tr_arith_p_place l p /\
               g IN group_carrier(galois_group(subfield_generated l {},l) I) /\
               erh_primes_is_frob l P g
               ==> C g = if tr_arith_fin_place_f k
                              (tr_arith_fin_place_comap k i P) = 1
                         then W(tr_arith_fin_place_comap k i P)
                         else Cx(&0))
        ==> vsum (erh_hecke_ones k p) W =
            Cx(&(extension_degree (subfield_generated k {},k) I)) *
            vsum (group_carrier(galois_group(subfield_generated l {},l) I))
                 (\g. C g * Cx(erh_primes_mass l g p))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = group_carrier(galois_group(subfield_generated (l:B ring) {},l) I)` THEN
  SUBGOAL_THEN `FINITE(G:(B->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  ABBREV_TAC `Fn = \u:A->bool. if tr_arith_fin_place_f k u = 1 then W u
                                else Cx(&0)` THEN
  SUBGOAL_THEN
   `vsum G (\g. (C:(B->B)->complex) g * Cx(erh_primes_mass l g p)) =
    vsum (tr_arith_p_place l p)
      (\P. Cx(tr_arith_place_weight l (INR P)) *
           (Fn:(A->bool)->complex)(tr_arith_fin_place_comap k (i:A->B) P))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `FINITE(tr_arith_p_place (l:B ring) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME]; ALL_TAC] THEN
  REWRITE_TAC[erh_primes_mass; erh_primes_frob_places] THEN
  REWRITE_TAC[GSYM VSUM_CX] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_RESTRICT;
           ASSUME `FINITE(tr_arith_p_place (l:B ring) p)`] THEN
  REWRITE_TAC[VSUM_RESTRICT_SET] THEN
  MP_TAC(ISPECL
   [`\(g:B->B) (P:B->bool).
       if erh_primes_is_frob l P g
       then (C:(B->B)->complex) g * Cx(tr_arith_place_weight l (INR P))
       else vec 0`;
    `G:(B->B)->bool`; `tr_arith_p_place (l:B ring) p`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] ERH_PRIMES_FROB_RESTRICT_FROB_Q) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_MEM_P_PLACES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `F1 = frobenius_element(subfield_generated (l:B ring) {},l) I
                     (ring_of_integers l) P` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(F1:B->B) IN G /\ erh_primes_is_frob l P F1` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum G (\g:B->B. if g = F1
                     then (C:(B->B)->complex) F1 *
                          Cx(tr_arith_place_weight (l:B ring) (INR P))
                     else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ];
    ASM_SMT_TAC[VSUM_DELTA; COMPLEX_MUL_SYM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_PRIMES_WEIGHT_PUSH] THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN `~(&d:real = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(tr_arith_p_place (k:A ring) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `Cx(&d) * vsum (tr_arith_p_place (k:A ring) p)
               (\u. if tr_arith_fin_place_f k u = 1
                    then Cx(inv(&d)) * (W:(A->bool)->complex) u
                    else vec 0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_RESTRICT;
             ASSUME `FINITE(tr_arith_p_place (k:A ring) p)`] THEN
    ASM_SMT_TAC[COMPLEX_MUL_ASSOC; CX_MUL; REAL_MUL_RINV; COMPLEX_MUL_LID;
      erh_hecke_ones];
    AP_TERM_TAC THEN ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_RZERO; COMPLEX_VEC_0;
      tr_arith_place_weight; TR_ARITH_PLACE_DEG_FIN; tr_arith_fin_place_deg;
      real_div]]);;

let ERH_PRIMES_EVENTUALLY_SUM_ONES = prove
 (`!(k:A ring) (l:B ring) (i:A->B) (C:(B->B)->complex)
    (W:(A->bool)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\
        FINITE {p | prime p /\
                    ~(!P g. P IN tr_arith_p_place l p /\
                            g IN group_carrier
                                   (galois_group(subfield_generated l {},l) I) /\
                            erh_primes_is_frob l P g
                            ==> C g =
                                if tr_arith_fin_place_f k
                                     (tr_arith_fin_place_comap k i P) = 1
                                then W(tr_arith_fin_place_comap k i P)
                                else Cx(&0))}
        ==> FINITE {p | prime p /\
                        ~(vsum (erh_hecke_ones k p) W =
                          Cx(&(extension_degree (subfield_generated k {},k) I)) *
                          vsum (group_carrier
                                  (galois_group(subfield_generated l {},l) I))
                               (\g. C g * Cx(erh_primes_mass l g p)))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPEC `l:B ring` ERH_PRIMES_EVENTUALLY_UNRAMIFIED) THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_EVENTUALLY_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ERH_PRIMES_FROB_ZETA_SUM_ONES_AT]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius residues detect the degree-one primes of k.                 *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_FROB_ZETA = prove
 (`!(k:A ring) (l:B ring) (i:A->B) (r:(B->B)->complex->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\
        (!g. g IN group_carrier(galois_group(subfield_generated l {},l) I)
             ==> rh_primes_prime_analytic (erh_primes_prime_weight l g) (r g)
                   (extension_degree (subfield_generated l {},l) I))
        ==> rh_primes_has_residues
              (\p. Cx(&(CARD(erh_hecke_ones k p))) * Cx(rh_primes_d_log p))
              (\s. Cx(&(extension_degree (subfield_generated k {},k) I)) *
                   vsum (group_carrier
                           (galois_group(subfield_generated l {},l) I))
                        (\g. if !x. x IN ring_carrier k ==> g(i x) = i x
                             then r g s else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = group_carrier(galois_group(subfield_generated (l:B ring) {},l) I)` THEN
  SUBGOAL_THEN `FINITE(G:(B->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  ABBREV_TAC `C = \g:B->B. if !x. x IN ring_carrier k ==> g((i:A->B) x) = i x
                          then Cx(&1) else Cx(&0)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`; `C:(B->B)->complex`;
                 `\u:A->bool. Cx(&1)`] ERH_PRIMES_EVENTUALLY_SUM_ONES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(MESON[FINITE_EMPTY] `(s:num->bool) = {} ==> FINITE s`) THEN
    ASM_SMT_TAC[ERH_PRIMES_IS_FROB_FIXES_IFF];
    DISCH_THEN(LABEL_TAC "ev")] THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_CONGR_COFINITE THEN
  EXISTS_TAC
   `\p. Cx(&d) * vsum G (\g:B->B. (C:(B->B)->complex) g *
                                  Cx(erh_primes_prime_weight l g p))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\s. Cx(&d) * vsum G (\g:B->B. if !x. x IN ring_carrier k ==> g((i:A->B) x) = i x
                               then (r:(B->B)->complex->complex) g s else Cx(&0))) =
      (\z. Cx(&d) * vsum G (\g. (C:(B->B)->complex) g * r g z))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_MUL THEN
    MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_MUL THEN
    ASM_SMT_TAC[ETA_AX; rh_primes_prime_analytic];
    ALL_TAC] THEN
  REMOVE_THEN "ev" (MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN DISCH_TAC THEN
  REWRITE_TAC[erh_primes_prime_weight; CX_MUL; COMPLEX_MUL_ASSOC] THEN
  ASM_SMT_TAC[VSUM_COMPLEX_RMUL; COMPLEX_MUL_ASSOC; VSUM_CONST; ERH_HECKE_ONES_FINITE;
    COMPLEX_CMUL; COMPLEX_MUL_RID]);;
