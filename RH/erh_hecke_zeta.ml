(* ========================================================================= *)
(* The Dedekind zeta function as the L-function of the trivial Hecke         *)
(* character; existence of the pole-removed entire continuation for every    *)
(* number field, and the symmetry of its zeros in the critical strip.        *)
(*                                                                           *)
(* Encodings. The Dedekind zeta function of k is dedekind_zeta k             *)
(* (ANT/dedekind_zeta.ml; its Euler product is the library theorem           *)
(* DEDEKIND_ZETA_EULER_PRODUCT of that file). That g is a continuation is    *)
(* erh_is_continuation k g (RH/erh_dedekind_zeta.ml), and the meromorphic    *)
(* function that belongs to it is rh_meromorphic_zeta g (g s / (s - 1),      *)
(* value 0 at 1). The L-function of the trivial character is                 *)
(* erh_hecke_l k (\x. Cx(&1)) {}. That a continuation exists and that its    *)
(* zeros are symmetric have no constants of their own: they are stated in    *)
(* the theorems (ERH_HECKE_EXISTS_CONTINUATION,                              *)
(* ERH_HECKE_CONTINUATION_REFLECTS); the quantification over all number      *)
(* fields is the quantification over k:A ring with A free.                   *)
(*                                                                           *)
(* The reflection is stated for the continuation of the Dedekind zeta        *)
(* function only (ERH_HECKE_CONTINUATION_REFLECTS): the classical            *)
(* functional equation of the Dedekind zeta function.                        *)
(*                                                                           *)
(* Proofs. ERH_HECKE_CONTINUATION_REFLECTS is ERH_TATE_CONTINUATION_REFLECTS *)
(* of RH/erh_tate_polar.ml (the functional equation of Tate's integral for   *)
(* the trivial character); the other theorems use the L-theory of            *)
(* RH/erh_hecke_theory.ml and ANT/dedekind_zeta.ml.                          *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ANT/classgroup.ml";;
needs "RH/erh_dedekind_zeta.ml";;
needs "RH/erh_tate_polar.ml";;
needs "RH/erh_hecke_theory.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The trivial character's L-function is the Dedekind zeta function to the   *)
(* right of 1.                                                               *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA = prove
 (`!(k:A ring) s.
        number_field k /\ &1 < Re s
        ==> erh_hecke_l k (\x. Cx(&1)) {} s = dedekind_zeta k s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. cproduct {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) (P:A->bool) <= n}
                 (\P. inv(Cx(&1) -
                          inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)))` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; DEDEKIND_ZETA_EULER_PRODUCT] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place (k:A ring)`;
    `\P. inv(erh_hecke_euler_den (k:A ring) (\x. Cx(&1)) P s)`;
    `erh_hecke_l (k:A ring) (\x. Cx(&1)) {} s`;
    `\n. {P | prime_ideal (ring_of_integers k) P /\
              ~(P = {ring_0 k}) /\
              ideal_norm (ring_of_integers k) (P:A->bool) <= n}`]
   FAMILY_PRODUCTS_SEQUENTIALLY) THEN
  REWRITE_TAC[erh_hecke_euler_den; ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`;
                     `s:complex`] ERH_HECKE_L_EMPTY_EULER_PRODUCT) THEN
      ASM_REWRITE_TAC[ERH_HECKE_FINITE_ORDER_ONE; erh_hecke_euler_den;
                      ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID];
      X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                         ideal_norm (ring_of_integers k) (j:A->bool) <= n}` THEN
        ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; tr_arith_fin_place] THEN MESON_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        MESON_TAC[ARITH_RULE `a <= n ==> a <= n + 1`]];
      REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
      MESON_TAC[LE_REFL]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The continuations in normal form; their orders.                           *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_CONTINUATION_MERO_NF = prove
 (`!(k:A ring) g z.
        erh_is_continuation k g ==> erh_hecke_mero_nf (rh_meromorphic_zeta g) z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `z = Cx(&1)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[ERH_HECKE_MERO_NF_ANALYTIC; ERH_IS_CONTINUATION_ANALYTIC_AT]] THEN
  ASM_SMT_TAC[erh_is_continuation; erh_hecke_mero_nf; ANALYTIC_ON_SUBSET;
    ANALYTIC_ON_OPEN; OPEN_UNIV; rh_meromorphic_zeta; COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_1;
    complex_div; COMPLEX_MUL_SYM]);;

let ERH_HECKE_CONTINUATION_MERO_ORDER_EQ_0 = prove
 (`!(k:A ring) g z.
        erh_is_continuation k g
        ==> (erh_hecke_mero_order (rh_meromorphic_zeta g) z = &0 <=>
             ~(rh_meromorphic_zeta g z = Cx(&0)))`,
  ASM_SMT_TAC[ERH_HECKE_MERO_ORDER_EQ_0; ERH_HECKE_CONTINUATION_MERO_NF;
    ERH_IS_CONTINUATION_ORDER_NE_TOP]);;

(* ------------------------------------------------------------------------- *)
(* The meromorphic continuation is the trivial character's L-function.       *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_CONTINUATION_EQ_L = prove
 (`!(k:A ring) g.
        number_field k /\ erh_is_continuation k g
        ==> rh_meromorphic_zeta g = erh_hecke_l k (\x. Cx(&1)) {}`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ERH_HECKE_L_EQ THEN REWRITE_TAC[erh_hecke_is_l; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[ERH_IS_CONTINUATION_ANALYTIC_AT; ERH_HECKE_CONTINUATION_MERO_NF;
    ERH_HECKE_L_EMPTY_EULER_PRODUCT; ERH_HECKE_FINITE_ORDER_ONE;
    ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA; ERH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Existence of the continuation and the symmetry of the strip zeros.        *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_EXISTS_CONTINUATION = prove
 (`!k:A ring. number_field k ==> ?g. erh_is_continuation k g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`erh_hecke_l (k:A ring) (\x. Cx(&1)) {}`; `Cx(&1)`]
    ERH_HECKE_MERO_SIMPLE_POLE_REMOVE) THEN
  ASM_SMT_TAC[ERH_HECKE_L_ANALYTIC_OFF_ONE; ERH_HECKE_L_MERO_NF; ERH_HECKE_L_ORDER_ONE;
    ERH_HECKE_L_NOT_EVENTUALLY_ZERO; ERH_HECKE_FINITE_ORDER_ONE; ERH_HECKE_TRIVIAL_ONE;
    FINITE_EMPTY; erh_is_continuation; RE_CX;
    ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA]);;

let ERH_HECKE_CONTINUATION_REFLECTS = prove
 (`!(k:A ring) g s.
        number_field k /\ erh_is_continuation k g /\
        &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
        ==> g(Cx(&1) - s) = Cx(&0)`,
  MATCH_ACCEPT_TAC ERH_TATE_CONTINUATION_REFLECTS);;
