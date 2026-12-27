(* ========================================================================= *)
(* The generalized Riemann hypothesis for the Hecke L-functions of abelian   *)
(* extensions and for abelian Artin L-functions, deduced from the extended   *)
(* Riemann hypothesis of RH/extended_riemann_hypothesis.ml (applied to the   *)
(* upper field). Let l/k be a finite abelian Galois extension of number      *)
(* fields and psi a character of its Galois group.                           *)
(*                                                                           *)
(*  - ERH_GRH_HECKE_ABELIAN: if om is a finite-order Hecke character of k    *)
(*    whose Euler values erh_hecke_euler k om P agree with the Artin local   *)
(*    values artin_local_value (k,l) h psi P at all but finitely many        *)
(*    finite places P of k, then every zero of erh_hecke_l k om {} in        *)
(*    0 < Re s < 1 has Re s = 1/2;                                           *)
(*  - ERH_GRH_ARTIN_ABELIAN: there is an f that is analytic at every point   *)
(*    other than 1, entire if psi is not trivial on the Galois group, equal  *)
(*    to the abelian Artin L-series artin_abelian_lseries (k,l) h psi s for  *)
(*    Re s > 1, and whose zeros in 0 < Re s < 1 have Re s = 1/2.             *)
(*                                                                           *)
(* The local identity that the proofs rest on is in                          *)
(* RH/erh_grh_abelian_local.ml. For k = Q, RH/grh_hecke_rat.ml has           *)
(* the statement for every finite-order Hecke character, with no extension   *)
(* in the hypotheses.                                                        *)
(*                                                                           *)
(* Route. Write G for galois_group(k,l) h and L(s,om) for                    *)
(* erh_hecke_l k om {} s. ERH_HECKE_ARTIN_MATCH (RH/erh_hecke_cft.ml)        *)
(* gives every character chi of G a finite-order Hecke character OM chi      *)
(* with Euler values artin_local_value (k,l) h chi P at every finite place   *)
(* P (ERH_GRH_ABELIAN_MATCH_ALL). Let S be the finite set of places where    *)
(* some chi is ramified (ERH_GRH_BAD_FINITE, from                            *)
(* ERH_HECKE_FINITELY_RAMIFIED). Grouping the Euler product of               *)
(* dedekind_zeta l by the place below (FAMILY_PRODUCTS_FIBRES_FINITE) and    *)
(* using the local identity ERH_GRH_ABELIAN_LOCAL of                         *)
(* RH/erh_grh_abelian_local.ml off S gives, for Re s > 1                     *)
(* (ERH_GRH_ABELIAN_FACTOR):                                                 *)
(*    dedekind_zeta l s = E(s) times the product over chi of L(s,OM chi),    *)
(* E(s) the product over P in S of the local factor of dedekind_zeta l at P  *)
(* times the inverse local factors of the L(s,OM chi) at P, holomorphic on   *)
(* Re s > 0. ERH for l (ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE) and            *)
(* ERH_GRH_ZERO_TRANSFER of RH/erh_grh_factor.ml put the strip zeros of      *)
(* every L(s,OM chi) on the line (ERH_GRH_ABELIAN_CHARS). A character om as  *)
(* in ERH_GRH_HECKE_ABELIAN agrees in its Euler values with OM chi, chi the  *)
(* restriction of psi to G, off a finite set T                               *)
(* (ERH_GRH_ARTIN_LOCAL_VALUE_RESTRICTION), so the two L-functions differ    *)
(* by the Euler factors at T, which do not vanish off Re s = 0               *)
(* (ERH_GRH_L_ZERO_OFF). The Artin L-series is the Hecke L-function of the   *)
(* matching character for Re s > 1, as both are Euler products with the      *)
(* same factors (ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT of     *)
(* FLT/artinlmul.ml); no existence theorem of class field theory is          *)
(* used.                                                                     *)
(*                                                                           *)
(* Encodings: as in RH/erh_hecke_cft.ml.                                     *)
(*  - The extension is k:A ring, l:B ring, h:A->B with number_field k,       *)
(*    number_field l, ring_homomorphism(k,l) h, galois_extension(k,l) h and  *)
(*    abelian_group(galois_group(k,l) h); galois_extension and galois_group  *)
(*    are those of Library/galois.ml.                                        *)
(*  - psi is a function on the automorphisms B->B with                       *)
(*    group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi;   *)
(*    that it is not trivial is ?g. g IN group_carrier(galois_group(k,l) h)  *)
(*    /\ ~(psi g = Cx(&1)). The set of the characters of G is                *)
(*    erh_hecke_dual G (RH/erh_hecke_dual.ml: the homomorphisms that are     *)
(*    EXTENSIONAL on the carrier), and a family of Hecke characters indexed  *)
(*    by them is a function OM from (B->B)->complex to the characters of     *)
(*    the ideles of k.                                                       *)
(*  - om is a function on the ideles of k with                               *)
(*    finite_order_hecke_character k om (FLT/heckechar.ml); its Euler        *)
(*    values and its L-function erh_hecke_l k om {} are those of             *)
(*    RH/erh_hecke_defs.ml and RH/erh_hecke_l.ml.                            *)
(*  - artin_unramified_at (k,l) h psi P and artin_local_value (k,l) h psi P  *)
(*    (FLT/artinabelian.ml): psi is 1 on the inertia group of the            *)
(*    prime of l above P that the definition chooses; the value of psi at    *)
(*    the Frobenius element of that prime if so, and 0 if not.               *)
(*    artin_abelian_lseries (k,l) h psi s (same file) is the Dirichlet       *)
(*    series of the coefficients artin_abelian_coeff (k,l) h psi n.          *)
(*                                                                           *)
(* Lemmas: ERH_GRH_FAMILY_PRODUCTS_CPRODUCT (finite products of family       *)
(* products), ERH_GRH_FAMILY_PRODUCTS_CORRECT (two Euler products that       *)
(* differ at finitely many factors), ERH_GRH_IS_L_EULER_EQ_OFF,              *)
(* ERH_GRH_L_EULER_EQ_OFF and ERH_GRH_L_ZERO_OFF (Hecke L-functions whose    *)
(* Euler values agree off a finite set), ERH_GRH_ANALYTIC_POINTWISE, and     *)
(* ERH_GRH_ABELIAN_FACTOR for any finite S containing the ramified places.   *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/extended_riemann_hypothesis.ml";;
needs "RH/erh_grh_abelian_local.ml";;
needs "FLT/artinlmul.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Euler products: finite products, and corrections at finitely many places. *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_FAMILY_PRODUCTS_CPRODUCT = prove
 (`!(X:C->bool) (s:A->bool) (f:C->A->complex) (z:C->complex).
        FINITE X /\ (!x. x IN X ==> (f x family_products z x) s)
        ==> ((\P. cproduct X (\x. f x P)) family_products cproduct X z) s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`X:C->bool`,`X:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_CLAUSES; ERH_HECKE_L_FAMILY_PRODUCTS_FINITE_SUPPORT;
     FINITE_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  ASM_SMT_TAC[FAMILY_PRODUCTS_MUL]);;

let ERH_GRH_FAMILY_PRODUCTS_CORRECT = prove
 (`!(s:A->bool) S (Z:A->complex) C D z c.
        (Z family_products z) s /\ (C family_products c) s /\
        FINITE S /\ S SUBSET s /\
        (!P. P IN s /\ ~(P IN S) ==> Z P = C P) /\
        (!P. P IN s ==> C P * D P = Cx(&1))
        ==> z = cproduct S (\P. Z P * D P) * c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `S:A->bool`;
                 `\P:A. if P IN S then (Z:A->complex) P * D P else Cx(&1)`]
    ERH_HECKE_L_FAMILY_PRODUCTS_FINITE_SUPPORT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC(ISPEC `s:A->bool` FAMILY_PRODUCTS_UNIQUE) THEN
  EXISTS_TAC `Z:A->complex` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC FAMILY_PRODUCTS_EQ THEN
  EXISTS_TAC `\P:A. (C:A->complex) P *
                    (if P IN S then (Z:A->complex) P * D P else Cx(&1))` THEN
  ASM_SIMP_TAC[FAMILY_PRODUCTS_MUL] THEN X_GEN_TAC `P:A` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RID] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `c * z * d:complex = z * (c * d)`] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RID]);;
(* ------------------------------------------------------------------------- *)
(* The matching Hecke characters and the ramified places.                    *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ABELIAN_MATCH_ALL = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?OM. !chi. chi IN erh_hecke_dual(galois_group(k,l) h)
                       ==> finite_order_hecke_character k (OM chi) /\
                           (erh_hecke_trivial k (OM chi) <=>
                            !g. g IN group_carrier(galois_group(k,l) h)
                                ==> chi g = Cx(&1)) /\
                           (!P. P IN tr_arith_fin_place k
                                ==> (hecke_unramified_at k (OM chi) P <=>
                                     artin_unramified_at (k,l) h chi P) /\
                                    erh_hecke_euler k (OM chi) P =
                                    artin_local_value (k,l) h chi P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  ASM_SMT_TAC[ERH_HECKE_ARTIN_MATCH;
    ERH_HECKE_DUAL_IMP_HOMOMORPHISM]);;

let ERH_GRH_BAD_FINITE = prove
 (`!(k:A ring) (l:B ring) h OM.
        number_field k /\ FINITE(erh_hecke_dual(galois_group(k,l) h)) /\
        (!chi. chi IN erh_hecke_dual(galois_group(k,l) h)
               ==> finite_order_hecke_character k (OM chi) /\
                   (!P. P IN tr_arith_fin_place k
                        ==> (hecke_unramified_at k (OM chi) P <=>
                             artin_unramified_at (k,l) h chi P)))
        ==> FINITE {P | P IN tr_arith_fin_place k /\
                        ?chi. chi IN erh_hecke_dual(galois_group(k,l) h) /\
                              ~artin_unramified_at (k,l) h chi P}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\chi. {P | P IN tr_arith_fin_place (k:A ring) /\
                              ~hecke_unramified_at k (OM chi) P})
                  (erh_hecke_dual(galois_group(k,l) (h:A->B))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[ERH_HECKE_FINITELY_RAMIFIED; finite_order_hecke_character];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The factorization of dedekind_zeta l s for Re s > 1.                      *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ABELIAN_FACTOR = prove
 (`!(k:A ring) (l:B ring) h OM S s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        (!chi. chi IN erh_hecke_dual(galois_group(k,l) h)
               ==> finite_order_hecke_character k (OM chi) /\
                   (!P. P IN tr_arith_fin_place k
                        ==> erh_hecke_euler k (OM chi) P =
                            artin_local_value (k,l) h chi P)) /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        (!P chi. P IN tr_arith_fin_place k /\ ~(P IN S) /\
                 chi IN erh_hecke_dual(galois_group(k,l) h)
                 ==> artin_unramified_at (k,l) h chi P) /\
        &1 < Re s
        ==> dedekind_zeta l s =
            cproduct S
              (\P. cproduct (tr_arith_fin_place_above k l h P)
                     (\Q. inv(Cx(&1) -
                              inv(Cx(&(ideal_norm (ring_of_integers l) Q))
                                  cpow s))) *
                   cproduct (erh_hecke_dual(galois_group(k,l) h))
                     (\chi. erh_hecke_euler_den k (OM chi) P s)) *
            cproduct (erh_hecke_dual(galois_group(k,l) h))
              (\chi. erh_hecke_l k (OM chi) {} s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(erh_hecke_dual(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ERH_HECKE_DUAL_FINITE; ERH_GRH_FINITE_GALOIS];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_GRH_FAMILY_PRODUCTS_CORRECT THEN
  EXISTS_TAC `tr_arith_fin_place(k:A ring)` THEN
  EXISTS_TAC
   `\P. cproduct (erh_hecke_dual(galois_group(k:A ring,l:B ring) h))
          (\chi. inv(erh_hecke_euler_den k (OM chi) P s))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`tr_arith_fin_place_comap (k:A ring) (h:A->B)`;
                   `tr_arith_fin_place (l:B ring)`;
                   `tr_arith_fin_place (k:A ring)`;
                   `\Q. inv(Cx(&1) -
                            inv(Cx(&(ideal_norm
                                     (ring_of_integers (l:B ring)) Q))
                                cpow s))`;
                   `dedekind_zeta (l:B ring) s`]
      FAMILY_PRODUCTS_FIBRES_FINITE) THEN
    ASM_SIMP_TAC[ERH_GRH_DEDEKIND_EULER_PLACES; GSYM tr_arith_fin_place_above;
      TR_ARITH_FIN_PLACE_COMAP_IN; TR_ARITH_FIN_PLACE_ABOVE_FINITE];
    MATCH_MP_TAC ERH_GRH_FAMILY_PRODUCTS_CPRODUCT THEN
    ASM_SMT_TAC[ERH_HECKE_L_EMPTY_EULER_PRODUCT];
    ASM_SMT_TAC[CPRODUCT_INV; TR_ARITH_FIN_PLACE_ABOVE_FINITE;
      ERH_GRH_ABELIAN_LOCAL; CPRODUCT_EQ; erh_hecke_euler_den];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN ASM_SMT_TAC[CPRODUCT_EQ_1;
      COMPLEX_MUL_LINV; ERH_HECKE_L_DEN_NONZERO]]);;
(* ------------------------------------------------------------------------- *)
(* GRH for the L-functions of the characters of G.                           *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ANALYTIC_POINTWISE = prove
 (`!(f:complex->complex) s.
        (!z. z IN s ==> f analytic_on {z}) ==> f holomorphic_on s`,
  ASM_SMT_TAC[ANALYTIC_IMP_HOLOMORPHIC; analytic_on; IN_SING]);;

let ERH_GRH_ABELIAN_CHARS = prove
 (`!(k:A ring) (l:B ring) h OM.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        (!chi. chi IN erh_hecke_dual(galois_group(k,l) h)
               ==> finite_order_hecke_character k (OM chi) /\
                   (!P. P IN tr_arith_fin_place k
                        ==> (hecke_unramified_at k (OM chi) P <=>
                             artin_unramified_at (k,l) h chi P) /\
                            erh_hecke_euler k (OM chi) P =
                            artin_local_value (k,l) h chi P))
        ==> !chi s. chi IN erh_hecke_dual(galois_group(k,l) h) /\
                    &0 < Re s /\ Re s < &1 /\
                    erh_hecke_l k (OM chi) {} s = Cx(&0)
                    ==> Re s = &1 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(erh_hecke_dual(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ERH_HECKE_DUAL_FINITE; ERH_GRH_FINITE_GALOIS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_GRH_BAD_FINITE) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `S = {P | P IN tr_arith_fin_place (k:A ring) /\
             ?chi. chi IN erh_hecke_dual(galois_group(k,l) (h:A->B)) /\
                   ~artin_unramified_at (k,l) h chi P}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(S:(A->bool)->bool) SUBSET tr_arith_fin_place k` ASSUME_TAC
  THENL [EXPAND_TAC "S" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P chi. P IN tr_arith_fin_place k /\ ~(P IN S) /\
            chi IN erh_hecke_dual(galois_group(k:A ring,l:B ring) h)
            ==> artin_unramified_at (k,l) h chi P`
  ASSUME_TAC THENL [EXPAND_TAC "S" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`g:complex->complex`;
    `\s. cproduct S
           (\P. cproduct (tr_arith_fin_place_above k l (h:A->B) P)
                  (\Q. inv(Cx(&1) -
                           inv(Cx(&(ideal_norm (ring_of_integers l) Q))
                               cpow s))) *
                cproduct (erh_hecke_dual(galois_group(k,l) h))
                  (\chi. erh_hecke_euler_den k (OM chi) P s))`;
    `\chi:(B->B)->complex. erh_hecke_l (k:A ring) (OM chi) {}`;
    `erh_hecke_dual(galois_group(k:A ring,l:B ring) h)`]
    ERH_GRH_ZERO_TRANSFER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[HOLOMORPHIC_ON_CPRODUCT; TR_ARITH_FIN_PLACE_ABOVE_FINITE;
          tr_arith_fin_place_above; IN_ELIM_THM;
          ERH_GRH_EULER_LOCAL_HOLOMORPHIC];
        MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; ERH_HECKE_EULER_DEN_HOLOMORPHIC]];
      ASM_SMT_TAC[ERH_GRH_ANALYTIC_POINTWISE; ERH_HECKE_L_ANALYTIC_OFF_ONE;
        FINITE_EMPTY];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPEC_ALL ERH_GRH_ABELIAN_FACTOR) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_AC]];
    MESON_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Hecke L-functions whose Euler values agree off a finite set.              *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_IS_L_EULER_EQ_OFF = prove
 (`!(k:A ring) om1 om2 S.
        (!P. P IN tr_arith_fin_place k /\ ~(P IN S)
             ==> erh_hecke_euler k om1 P = erh_hecke_euler k om2 P)
        ==> erh_hecke_is_l k om1 S = erh_hecke_is_l k om2 S`,
  ASM_SMT_TAC[FUN_EQ_THM; erh_hecke_is_l; FAMILY_PRODUCTS_IFF;
    erh_hecke_euler_den]);;

let ERH_GRH_L_EULER_EQ_OFF = prove
 (`!(k:A ring) om1 om2 S.
        (!P. P IN tr_arith_fin_place k /\ ~(P IN S)
             ==> erh_hecke_euler k om1 P = erh_hecke_euler k om2 P)
        ==> erh_hecke_l k om1 S = erh_hecke_l k om2 S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_l] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ERH_GRH_IS_L_EULER_EQ_OFF) THEN
  REWRITE_TAC[]);;

let ERH_GRH_L_ZERO_OFF = prove
 (`!(k:A ring) om1 om2 S s.
        number_field k /\ finite_order_hecke_character k om1 /\
        finite_order_hecke_character k om2 /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN S)
             ==> erh_hecke_euler k om1 P = erh_hecke_euler k om2 P) /\
        ~(Re s = &0) /\ erh_hecke_l k om1 {} s = Cx(&0)
        ==> erh_hecke_l k om2 {} s = Cx(&0)`,
  ASM_SMT_TAC[ERH_HECKE_L_EXCISE; ERH_GRH_L_EULER_EQ_OFF; CPRODUCT_EQ_0;
    ERH_HECKE_L_DEN_NONZERO; COMPLEX_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* Artin local values depend only on psi on the Galois group.                *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ARTIN_LOCAL_VALUE_RESTRICTION = prove
 (`!(k:A ring) (l:B ring) h psi P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ P IN tr_arith_fin_place k
        ==> artin_local_value (k,l) h
              (RESTRICTION (group_carrier(galois_group(k,l) h)) psi) P =
            artin_local_value (k,l) h psi P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_GRH_PRIME_ABOVE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SELECT_RULE) THEN
  REWRITE_TAC[artin_local_value; artin_unramified_at] THEN
  ABBREV_TAC `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\
                       IMAGE (h:A->B) P SUBSET Q` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM] o
    check (fun th -> rand(concl th) = `tr_arith_fin_place (k:A ring)`)) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
  ASM_SMT_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET;
    RESTRICTION]);;
(* ------------------------------------------------------------------------- *)
(* The two main theorems.                                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_HECKE_ABELIAN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) om s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        finite_order_hecke_character k om /\
        FINITE {P | P IN tr_arith_fin_place k /\
                    ~(erh_hecke_euler k om P =
                      artin_local_value (k,l) h psi P)} /\
        &0 < Re s /\ Re s < &1 /\ erh_hecke_l k om {} s = Cx(&0)
        ==> Re s = &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_GRH_ABELIAN_MATCH_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `OM:((B->B)->complex)->adele->complex`) THEN
  MP_TAC(SPEC_ALL ERH_GRH_ABELIAN_CHARS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[ERH_HECKE_DUAL_RESTRICTION; ERH_GRH_L_ZERO_OFF;
    ERH_GRH_ARTIN_LOCAL_VALUE_RESTRICTION]);;

let ERH_GRH_ARTIN_ABELIAN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> ?f. (!z. ~(z = Cx(&1)) ==> f analytic_on {z}) /\
                ((?g. g IN group_carrier(galois_group(k,l) h) /\
                      ~(psi g = Cx(&1)))
                 ==> f holomorphic_on (:complex)) /\
                (!s. &1 < Re s ==> f s = artin_abelian_lseries (k,l) h psi s) /\
                (!s. &0 < Re s /\ Re s < &1 /\ f s = Cx(&0)
                     ==> Re s = &1 / &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_ARTIN_MATCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:adele->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `erh_hecke_l (k:A ring) om {}` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_L_ANALYTIC_OFF_ONE; FINITE_EMPTY];
    ASM_SMT_TAC[ERH_GRH_ANALYTIC_POINTWISE; ERH_HECKE_L_ANALYTIC;
      FINITE_EMPTY];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `tr_arith_fin_place (k:A ring)`
      FAMILY_PRODUCTS_UNIQUE) THEN
    EXISTS_TAC `\P. inv(erh_hecke_euler_den (k:A ring) om P s)` THEN
    ASM_SIMP_TAC[ERH_HECKE_L_EMPTY_EULER_PRODUCT] THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_EQ THEN
    EXISTS_TAC
     `\v. inv(Cx(&1) - artin_local_value (k,l) (h:A->B) psi v *
                       inv(Cx(&(ideal_norm (ring_of_integers k) v))
                           cpow s))` THEN
    ASM_SMT_TAC[erh_hecke_euler_den;
      ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT; family_products;
      dist; tr_arith_fin_place];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_GRH_HECKE_ABELIAN THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_EMPTY]]);;
