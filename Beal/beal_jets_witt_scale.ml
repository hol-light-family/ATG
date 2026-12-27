(* ========================================================================= *)
(* Sections of elements of the unit ball of C_p in the stage rings have a    *)
(* zoomed valuation up to association (BEAL_SM_VAL_ASSOCIATED_SEC); the pull *)
(* of a Witt window along the product with the Teichmuller element of a      *)
(* section is the tilted window (BEAL_SM_VIEW_PULL_WITT_SEC); and the two    *)
(* kernel lemmas (BEAL_SM_HAS_VIEW_WITT_KERNEL, _HAS_VIEW_SCALAR_KERNEL): a  *)
(* tapped Witt vector (resp. scalar) that vanishes modulo p (resp. p ^ n)    *)
(* has every window of small energy.                                         *)
(*                                                                           *)
(*   beal_sm_sample k v e av Z ff x z  a section, the precision chosen by ff *)
(*                                     as a function of the stage precision  *)
(*   BEAL_SM_CP_NE                     beal_sm_cp of a nonzero element is    *)
(*                                     not zero                              *)
(*   BEAL_SM_SAMPLE_DVD                any two samples of x divide each      *)
(*                                     other eventually                      *)
(*   BEAL_SM_VIEW_PULL_WITT_DVD        the pulls of a Witt window along two  *)
(*                                     scalings, one scalar dividing the     *)
(*                                     other eventually                      *)
(*   BEAL_SM_POW_ROOT                  a p^n-th root of p up to              *)
(*                                     divisibility, with its valuation      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z;    *)
(*   the window laws are the hypothesis beal_sm_window_laws k v kappa Z      *)
(*   (Beal/beal_profile_rules.ml); p is tr_arith_fin_place_res_prime k v.    *)
(* - C_p and the place datum (Beal/beal_scaled_model_padic.ml): a place      *)
(*   datum is a pair (e,av) with beal_place_abs_emb k v e av; C_p is         *)
(*   pbeal_cp av (type cp) with the norm pbeal_cnorm av; an element of C_p   *)
(*   is x with x IN ring_carrier (pbeal_cp av); beal_sm_cp k v e av Z i n x  *)
(*   and the section beal_sm_sec k v e av Z x z take the datum as arguments. *)
(*   Every statement that mentions them is for every datum.                  *)
(* - A sequence of scalars is y:beal_sm_iota->idx with y z in the carrier of *)
(*   beal_sm_r Z z AT EVERY z (the hypothesis of the scaling laws of         *)
(*   Beal/beal_profile_laws.ml); in the existentials the typing is inside.   *)
(*   Divisibility in a stage ring is ring_divides (beal_sm_r Z z) a b; the   *)
(*   zoomed valuation is beal_sm_val Z y d.                                  *)
(* - log is applied to the norm of a NONZERO element of C_p (a positive      *)
(*   argument) and to &p for the residue prime p.                            *)
(* - The Witt shape is the code Beal_shape_witt p n; the product with the    *)
(*   Teichmuller element of c is the scaling of the shape,                   *)
(*   beal_prof_shape_xscale (Beal_shape_witt p n) (beal_sm_r Z z) c          *)
(*   (BEAL_PROF_SHAPE_WITT_SCALE), the form in which                         *)
(*   BEAL_SM_VIEW_PULL_SCALE has it.                                         *)
(* - The kernel hypotheses are equations in the quotient rings of            *)
(*   Beal/beal_jets_late_ghost.ml: that a tapped Witt vector vanishes modulo *)
(*   p is beal_witt_map (beal_jets_red_mk p r)                               *)
(*   (beal_prof_shape_vec (Beal_shape_witt p n) r (x z w)) =                 *)
(*   ring_0 (beal_witt p n (beal_jets_red p r)), with the coordinate vector  *)
(*   of the code; that a tapped scalar vanishes modulo p ^ n is              *)
(*   beal_jets_red_mk (p EXP n) r (x z w) =                                  *)
(*   ring_0 (beal_jets_red (p EXP n) r) (r = beal_sm_r Z z). The world value *)
(*   is x.                                                                   *)
(* - BEAL_SM_POW_ROOT has no place datum in its statement (its proof takes   *)
(*   one from BEAL_PLACE_ABS_EMB_EXISTS and the root from                    *)
(*   PBEAL_M4_CP_NTH_ROOT).                                                  *)
(* - In the proof of BEAL_SM_VIEW_PULL_WITT_DVD quotients q z with           *)
(*   y z = x z * q z are taken at every z: the zero of the stage ring serves *)
(*   where x z does not divide y z.                                          *)
(* Inputs: Beal/beal_jets_late_ghost.ml (beal_jets_red),                     *)
(* Beal/beal_jets_witt_view.ml, Beal/beal_scaled_model_padic.ml (beal_sm_cp, *)
(* beal_sm_sec, the place datum; through it the completion pbeal_cp: norm    *)
(* of p, the unit ball).                                                     *)
(* Lemmas: BEAL_JETS_WITT_SCALE_PABS (a place datum lies above the residue   *)
(* prime), _AV (the absolute value of a laboratory on the arena field),      *)
(* _VEC, _CODE (codes and coordinate vectors at a Witt shape), _XSCALE (the  *)
(* scaling on the codes is the product with the Teichmuller element),        *)
(* _XSCALE_MUL (its composition with the Witt product), _MUL_DIV             *)
(* (x * (y / x) = y in a field), _CP_DIV (two approximations of an element   *)
(* of the unit ball and their quotient lie in the valuation ring).           *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_late_ghost.ml";;
needs "Beal/beal_jets_witt_view.ml";;
needs "Beal/beal_scaled_model_padic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sections and their valuations.                                            *)
(* ------------------------------------------------------------------------- *)

(* A section with an arbitrary choice of the precision as a function of the  *)
(* stage precision                                                           *)
let beal_sm_sample = new_definition
 `beal_sm_sample (k:K ring) (v:K->bool) (e:K->complex) (av:complex->real)
                 (Z:beal_sm) (ff:num->num) (x:cp) (z:beal_sm_iota) =
    beal_sm_red Z z
      (beal_sm_cp k v e av Z (FST z) (ff (beal_lm_prec (SND z))) x)`;;
(* The absolute value of a place datum lies above the residue prime *)
let BEAL_JETS_WITT_SCALE_PABS = prove
 (`!(k:K ring) v e av.
        beal_place_abs_emb k v e av
        ==> prime (tr_arith_fin_place_res_prime k v) /\
            pbeal_pabs (tr_arith_fin_place_res_prime k v) av`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_PABS) THEN
  REWRITE_TAC[BEAL_PABS]);;

(* The absolute value of a laboratory on the arena field *)
let BEAL_JETS_WITT_SCALE_AV = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i.
        beal_sm_scaled_model k v kappa Z
        ==> nonarchimedean_absolute_value (beal_sm_ring Z)
              (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))) /\
            absolute_value (beal_sm_ring Z)
              (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(SPEC `i:I` (MATCH_MP BEAL_SM_LAB_RING th))]) THEN
  MATCH_MP_TAC BEAL_CONE_PM_ULTRA THEN
  MATCH_MP_TAC BEAL_LM_PM THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ASM_MESON_TAC[BEAL_SM_LAB]);;

let BEAL_SM_CP_NE = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) i (n:num) x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        x IN ring_carrier (pbeal_cp av) /\ ~(x = ring_0 (pbeal_cp av))
        ==> ~(beal_sm_cp k v e av Z i n x = ring_0 (beal_sm_ring Z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `e:K->complex`;
    `av:complex->real`; `Z:beal_sm`; `i:I`; `n:num`; `x:cp`]
   BEAL_SM_AV_CP) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`i:I`] o MATCH_MP BEAL_JETS_WITT_SCALE_AV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTE_VALUE_0 o CONJUNCT2) THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < y ==> ~(&0 = y)`) THEN
  MATCH_MP_TAC RPOW_POS_LT THEN
  MATCH_MP_TAC PBEAL_M4_CP_NORM_POS_LT THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ASM_SMT_TAC[BEAL_JETS_WITT_SCALE_PABS]);;
(* In a field, x * (y / x) = y for x not zero *)
let BEAL_JETS_WITT_SCALE_MUL_DIV = prove
 (`!(f:A ring) x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ring_mul f x (ring_div f y x) = y`,
  FIELD_TAC);;

(* Two approximations of a nonzero element of the unit ball lie in the       *)
(* valuation ring of the laboratory, and so does their quotient              *)
let BEAL_JETS_WITT_SCALE_CP_DIV = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) i (m:num) (n:num) x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        x IN ring_carrier (pbeal_cp av) /\ pbeal_cnorm av x <= &1 /\
        ~(x = ring_0 (pbeal_cp av))
        ==> beal_sm_cp k v e av Z i m x IN beal_lm_o (beal_sm_lab Z i) /\
            ring_div (beal_sm_ring Z) (beal_sm_cp k v e av Z i n x)
                     (beal_sm_cp k v e av Z i m x) IN
            beal_lm_o (beal_sm_lab Z i) /\
            ring_mul (beal_sm_ring Z) (beal_sm_cp k v e av Z i m x)
              (ring_div (beal_sm_ring Z) (beal_sm_cp k v e av Z i n x)
                        (beal_sm_cp k v e av Z i m x)) =
            beal_sm_cp k v e av Z i n x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o SPEC `i:I` o
    MATCH_MP BEAL_JETS_WITT_SCALE_AV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_WITT_SCALE_PABS) THEN
  SUBGOAL_THEN `&0 < pbeal_cnorm av (x:cp)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_CP_NORM_POS_LT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o
    MATCH_MP BEAL_LM_O_SUBRING) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_SM_CP_MEM_O; BEAL_SM_CP_NE;
               BEAL_JETS_WITT_SCALE_MUL_DIV] THEN
  MATCH_MP_TAC BEAL_LM_MEM_O_OF_ALG THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; BEAL_SM_CP_MEM_O; BEAL_SM_AV_CP;
               REAL_DIV_REFL; REAL_LT_IMP_NZ; RPOW_POS_LT; REAL_LE_REFL;
               ALGEBRAIC_OVER_DIV; FIELD_EXTENSION_SUBFIELD_GENERATED;
               BEAL_SM_CP_ALG]);;
let BEAL_SM_SAMPLE_DVD = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) x ff gg.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        x IN ring_carrier (pbeal_cp av) /\ pbeal_cnorm av x <= &1 /\
        ~(x = ring_0 (pbeal_cp av))
        ==> eventually
              (\z. ring_divides (beal_sm_r Z z)
                     (beal_sm_sample k v e av Z ff x z)
                     (beal_sm_sample k v e av Z gg x z))
              (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_sm_sample; beal_sm_red; beal_sm_r] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB_RING) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `beal_sm_lab (Z:beal_sm) i`;
    `\n:num. ring_div (beal_sm_ring (Z:beal_sm))
               (beal_sm_cp (k:K ring) v e av Z i (gg n) x)
               (beal_sm_cp k v e av Z i (ff n) x)`]
   BEAL_LM_EVENTUALLY_MEM_S_SEQ) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `beal_sm_lab (Z:beal_sm) i`;
    `\n:num. beal_sm_cp (k:K ring) v e av (Z:beal_sm) i (ff n) x`]
   BEAL_LM_EVENTUALLY_MEM_S_SEQ) THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_SCALE_CP_DIV; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `j:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ring_divides; BEAL_LM_RED] THEN
  EXISTS_TAC
   `beal_lm_red (beal_sm_lab (Z:beal_sm) i) j
      (ring_div (beal_sm_ring Z)
         (beal_sm_cp (k:K ring) v e av Z i (gg (beal_lm_prec j)) x)
         (beal_sm_cp k v e av Z i (ff (beal_lm_prec j)) x))` THEN
  ASM_SIMP_TAC[BEAL_LM_RED; GSYM BEAL_LM_RED_MUL;
               BEAL_JETS_WITT_SCALE_CP_DIV]);;
let BEAL_SM_VAL_ASSOCIATED_SEC = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        x IN ring_carrier (pbeal_cp av) /\ pbeal_cnorm av x <= &1 /\
        ~(x = ring_0 (pbeal_cp av))
        ==> ?y. (!z. y z IN ring_carrier (beal_sm_r Z z)) /\
                beal_sm_val Z y (kappa * --(log (pbeal_cnorm av x))) /\
                eventually
                  (\z. ring_divides (beal_sm_r Z z) (y z)
                         (beal_sm_sec k v e av Z x z))
                  (beal_sm_uu Z) /\
                eventually
                  (\z. ring_divides (beal_sm_r Z z)
                         (beal_sm_sec k v e av Z x z) (y z))
                  (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `beal_sm_sample (k:K ring) v e av (Z:beal_sm) (\n:num. 0) x` THEN
  SUBGOAL_THEN
   `beal_sm_sec (k:K ring) v e av (Z:beal_sm) x =
    beal_sm_sample k v e av Z (\n:num. n) x`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sm_sec; beal_sm_sample]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SM_SAMPLE_DVD] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_WITT_SCALE_PABS) THEN
  SUBGOAL_THEN `&0 < pbeal_cnorm av (x:cp)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_CP_NORM_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_sm_sample; BEAL_SM_RED; beal_sm_val] THEN
  EXISTS_TAC `\i:I. beal_sm_cp (k:K ring) v e av (Z:beal_sm) i 0 x` THEN
  ASM_SIMP_TAC[BEAL_SM_CP_MEM_O; BEAL_SM_CP_NE; BEAL_SM_AV_CP;
               EVENTUALLY_TRUE; LIB_RLOG_POS; RPOW_POS_LT; LOG_RPOW] THEN
  REWRITE_TAC[REAL_ARITH `b * --(t * l) = (b * t) * --l`] THEN
  MATCH_MP_TAC REALLIM_RMUL THEN ASM_MESON_TAC[BEAL_SM_TENDSTO_BT]);;

(* ------------------------------------------------------------------------- *)
(* Witt windows under products with Teichmuller elements.                    *)
(* ------------------------------------------------------------------------- *)
(* Codes and coordinate vectors at a Witt shape (as in                       *)
(* Beal/beal_jets_witt_view.ml, restated here)                               *)
let BEAL_JETS_WITT_SCALE_VEC = prove
 (`!(p:num) (n:num) (r:(idx)ring) c.
        prime p /\ c IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_vec (Beal_shape_witt p n) r c IN
            ring_carrier (beal_witt p n r) /\
            beal_prof_shape_code (Beal_shape_witt p n)
              (beal_prof_shape_vec (Beal_shape_witt p n) r c) = c`,
  MATCH_ACCEPT_TAC BEAL_JETS_WITT_VIEW_VEC);;

let BEAL_JETS_WITT_SCALE_CODE = prove
 (`!(p:num) (n:num) (r:(idx)ring) u.
        prime p /\ u IN ring_carrier (beal_witt p n r)
        ==> beal_prof_shape_code (Beal_shape_witt p n) u IN
            beal_prof_shape_x (Beal_shape_witt p n) r /\
            beal_prof_shape_vec (Beal_shape_witt p n) r
              (beal_prof_shape_code (Beal_shape_witt p n) u) = u`,
  MATCH_ACCEPT_TAC BEAL_JETS_WITT_VIEW_CODE);;

(* The scaling of a Witt shape on the codes is the product with the          *)
(* Teichmuller element                                                       *)
let BEAL_JETS_WITT_SCALE_XSCALE = prove
 (`!(p:num) (n:num) (r:(idx)ring) a t.
        prime p /\ a IN ring_carrier r /\
        t IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_xscale (Beal_shape_witt p n) r a t =
            beal_prof_shape_code (Beal_shape_witt p n)
              (ring_mul (beal_witt p n r) (beal_witt_teich r n a)
                 (beal_prof_shape_vec (Beal_shape_witt p n) r t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_prof_shape_xscale] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC BEAL_PROF_SHAPE_WITT_SCALE THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_SCALE_VEC]);;

(* The Witt product with the code of a Teichmuller element after a scaling   *)
(* is the scaling by the product                                             *)
let BEAL_JETS_WITT_SCALE_XSCALE_MUL = prove
 (`!(p:num) (n:num) (r:(idx)ring) a q t.
        prime p /\ a IN ring_carrier r /\ q IN ring_carrier r /\
        t IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_bilin_xf (Beal_shape_witt p n)
              (Beal_shape_witt p n) (Beal_shape_witt p n)
              (Beal_shape_bilin_witt_mul p n) r
              (beal_prof_shape_code (Beal_shape_witt p n)
                 (beal_witt_teich r n q))
              (beal_prof_shape_xscale (Beal_shape_witt p n) r a t) =
            beal_prof_shape_xscale (Beal_shape_witt p n) r
              (ring_mul r a q) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`] BEAL_WITT_TEICH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_SCALE_XSCALE; RING_MUL; beal_prof_shape_bilin_xf;
               beal_prof_shape_bilin_f; BEAL_JETS_WITT_SCALE_CODE;
               BEAL_JETS_WITT_SCALE_VEC; RING_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let BEAL_SM_VIEW_PULL_WITT_DVD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c a f (n:num) x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        (!z. y z IN ring_carrier (beal_sm_r Z z)) /\
        eventually (\z. ring_divides (beal_sm_r Z z) (x z) (y z))
                   (beal_sm_uu Z)
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup
                        (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                        (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup
                        (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                        (beal_sm_r Z z))
                 (beal_sm_view Z c
                    (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                    a f)
                 (beal_cone_up a)
                 (\z. beal_prof_shape_xscale
                        (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                        (beal_sm_r Z z) (y z)))
              (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup
                        (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                        (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup
                        (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                        (beal_sm_r Z z))
                 (beal_sm_view Z c
                    (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                    a f)
                 (beal_cone_up a)
                 (\z. beal_prof_shape_xscale
                        (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                        (beal_sm_r Z z) (x z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN
   `?q. (!z. q z IN ring_carrier (beal_sm_r (Z:beal_sm) z)) /\
        eventually
         (\z. (y:beal_sm_iota->idx) z =
              ring_mul (beal_sm_r Z z) ((x:beal_sm_iota->idx) z) (q z))
         (beal_sm_uu Z)`
   (X_CHOOSE_THEN `q:beal_sm_iota->idx`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yq")))
  THENL
   [SUBGOAL_THEN
     `!z. ?d. d IN ring_carrier (beal_sm_r (Z:beal_sm) z) /\
              (ring_divides (beal_sm_r Z z)
                 ((x:beal_sm_iota->idx) z) ((y:beal_sm_iota->idx) z)
               ==> y z = ring_mul (beal_sm_r Z z) (x z) d)`
    MP_TAC THENL [MESON_TAC[ring_divides; RING_0]; ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:beal_sm_iota->idx` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_sm_world`; `u:beal_sm_value`] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS;
               BEAL_SM_VIEW; BEAL_PROF_SHAPE_XSCALE] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_WITT_VIEW_HAS_TAP) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS;
               BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] BEAL_SM_HAS_VIEW_BILIN_CONST)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Beal_shape_witt p n`;
    `Beal_shape_witt p n`; `Beal_shape_bilin_witt_mul p n`;
    `\z. beal_prof_shape_code (Beal_shape_witt p n)
           (beal_witt_teich (beal_sm_r (Z:beal_sm) z) n
              ((q:beal_sm_iota->idx) z))`]) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_MUL_OP; BEAL_JETS_WITT_SCALE_CODE;
               BEAL_WITT_TEICH; BEAL_JETS_WITT_SCALE_XSCALE_MUL] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`;
      `\z. beal_prof_shape_xgroup (Beal_shape_witt p n)
             (beal_sm_r (Z:beal_sm) z)`; rand(concl th)]) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_SM_SERIES; BEAL_SM_VIEW; beal_pc_val;
               BEAL_PROF_SHAPE_XGROUP; BEAL_JETS_WITT_SCALE_XSCALE;
               BEAL_JETS_WITT_SCALE_CODE; RING_MUL; BEAL_WITT_TEICH;
               BEAL_JETS_WITT_SCALE_VEC] THEN
  USE_THEN "yq" (MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
  ASM_SIMP_TAC[BEAL_WITT_TEICH]);;
let BEAL_SM_VIEW_PULL_WITT_SEC = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) c a f (n:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_place_abs_emb k v e av /\
        beal_prof_radial a f /\
        x IN ring_carrier (pbeal_cp av) /\ pbeal_cnorm av x <= &1 /\
        ~(x = ring_0 (pbeal_cp av))
        ==> beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup
                     (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                     (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup
                     (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                     (beal_sm_r Z z))
              (beal_sm_view Z c
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n) a f)
              (beal_cone_up a)
              (\z. beal_prof_shape_xscale
                     (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                     (beal_sm_r Z z) (beal_sm_sec k v e av Z x z)) =
            beal_sm_view Z c
              (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n) a
              (\r. max a (f r - (kappa * --(log (pbeal_cnorm av x))) / r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_VAL_ASSOCIATED_SEC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_sm_iota->idx` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `a:real`; `f:real->real`; `n:num`] BEAL_SM_VIEW_PULL_WITT_DVD) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`y:beal_sm_iota->idx`;
                  `beal_sm_sec (k:K ring) v e av (Z:beal_sm) x`] th) THEN
    MP_TAC(SPECL [`beal_sm_sec (k:K ring) v e av (Z:beal_sm) x`;
                  `y:beal_sm_iota->idx`] th)) THEN
  ASM_SIMP_TAC[BEAL_SM_SEC; IMP_IMP] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP BEAL_PC_PROBE_LE_ANTISYM o
    ONCE_REWRITE_RULE[CONJ_SYM]) THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_PULL_SCALE]);;
(* A p^n-th root of p up to divisibility, with its valuation *)
let BEAL_SM_POW_ROOT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num).
        beal_sm_scaled_model k v kappa Z
        ==> ?y. (!z. y z IN ring_carrier (beal_sm_r Z z)) /\
                beal_sm_val Z y
                  (kappa * (log(&(tr_arith_fin_place_res_prime k v)) /
                            &(tr_arith_fin_place_res_prime k v) pow n)) /\
                eventually
                  (\z. ring_divides (beal_sm_r Z z)
                         (ring_pow (beal_sm_r Z z) (y z)
                            (tr_arith_fin_place_res_prime k v EXP n))
                         (ring_of_num (beal_sm_r Z z)
                            (tr_arith_fin_place_res_prime k v)))
                  (beal_sm_uu Z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`] BEAL_PLACE_ABS_EMB_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:K->complex`; `av:complex->real`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_WITT_SCALE_PABS) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  MP_TAC(ISPECL
   [`p:num`; `av:complex->real`; `ring_of_num (pbeal_cp av) p`;
    `(p:num) EXP n`] PBEAL_M4_CP_NTH_ROOT) THEN
  ASM_SIMP_TAC[RING_OF_NUM; EXP_EQ_0; PRIME_IMP_NZ; PBEAL_M4_CP_NORM_P] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:cp` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_cnorm av (x0:cp) <= &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x0 = ring_0 (pbeal_cp av))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
     (REAL_ARITH `x = inv p ==> &0 < inv p ==> ~(x = &0)`)) THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_NORM_0; REAL_POW_ZERO; EXP_EQ_0; PRIME_IMP_NZ;
                 REAL_LT_INV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pbeal_cnorm av (x0:cp)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_CP_NORM_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `e:K->complex`;
    `av:complex->real`; `Z:beal_sm`; `x0:cp`]
   BEAL_SM_VAL_ASSOCIATED_SEC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `y:beal_sm_iota->idx` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `log (&p) / &p pow n = --log (pbeal_cnorm av (x0:cp))`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `log` o check (fun th ->
      is_eq(concl th) && rand(concl th) = `inv(&p)`)) THEN
    SUBGOAL_THEN `&0 < &p /\ &0 < &p pow n` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_POW; LOG_INV; GSYM REAL_OF_NUM_POW] THEN
    UNDISCH_TAC `&0 < &p pow n` THEN CONV_TAC REAL_FIELD;
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `e:K->complex`;
      `av:complex->real`; `Z:beal_sm`; `x0:cp`; `(p:num) EXP n`]
     BEAL_SM_SEC_POW) THEN
    ASM_SIMP_TAC[BEAL_SM_SEC_NAT_CAST] THEN
    UNDISCH_TAC
     `eventually
       (\z. ring_divides (beal_sm_r (Z:beal_sm) z) ((y:beal_sm_iota->idx) z)
              (beal_sm_sec (k:K ring) v e av Z x0 z))
       (beal_sm_uu Z)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    SIMP_TAC[RING_DIVIDES_POW_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)
let BEAL_SM_HAS_VIEW_WITT_KERNEL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f (n:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * (log(&(tr_arith_fin_place_res_prime k v)) /
                          &(tr_arith_fin_place_res_prime k v) pow n)) /\
        beal_pc_world_has W
          (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
             (\z. beal_prof_shape_xgroup
                    (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                    (beal_sm_r Z z))
             (beal_cone_up a)) x /\
        (!z w. beal_witt_map
                 (beal_jets_red_mk (tr_arith_fin_place_res_prime k v)
                                   (beal_sm_r Z z))
                 (beal_prof_shape_vec
                    (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                    (beal_sm_r Z z) (x z w)) =
               ring_0
                 (beal_witt (tr_arith_fin_place_res_prime k v) n
                    (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                   (beal_sm_r Z z))))
        ==> beal_pc_world_has W
              (beal_sm_view Z c
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n) a f)
              x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  MP_TAC(SPEC_ALL BEAL_SM_POW_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_sm_iota->idx` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_WITT_VIEW_HAS_TAP) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS;
               BEAL_PROF_SHAPE_XGROUP] THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_HAS_VIEW_OF_RANGE THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `y:beal_sm_iota->idx`;
    `kappa * log (&p) / &p pow n`] THEN
  ASM_REWRITE_TAC[beal_pc_val] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
  X_GEN_TAC `z:beal_sm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `w:beal_sm_samples` THEN
  MP_TAC(ISPECL
   [`p:num`; `n:num`; `beal_sm_r (Z:beal_sm) z`; `(y:beal_sm_iota->idx) z`;
    `beal_prof_shape_vec (Beal_shape_witt p n) (beal_sm_r (Z:beal_sm) z)
       ((x:beal_sm_value) z w)`] BEAL_JETS_W_TEICH_DVD_OF_REDUCTION) THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_SCALE_VEC; ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `dv:num->idx`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) o CONJUNCT2) THEN
  EXISTS_TAC `beal_prof_shape_code (Beal_shape_witt p n) (dv:num->idx)` THEN
  ASM_SIMP_TAC[BEAL_JETS_WITT_SCALE_XSCALE; BEAL_JETS_WITT_SCALE_CODE;
               BEAL_JETS_WITT_SCALE_VEC]);;
let BEAL_SM_HAS_VIEW_SCALAR_KERNEL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f (n:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * (&n * log(&(tr_arith_fin_place_res_prime k v)))) /\
        beal_pc_world_has W
          (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
             (\z. ring_additive_group (beal_sm_r Z z)) (beal_cone_up a)) x /\
        (!z w. beal_jets_red_mk (tr_arith_fin_place_res_prime k v EXP n)
                                (beal_sm_r Z z) (x z w) =
               ring_0 (beal_jets_red (tr_arith_fin_place_res_prime k v EXP n)
                                     (beal_sm_r Z z)))
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_WITT_VIEW_HAS_TAP) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_JETS_WITT_VIEW_GROUPS_ID;
               RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_HAS_VIEW_OF_DVD THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`;
    `\z. ring_pow (beal_sm_r (Z:beal_sm) z)
           (ring_of_num (beal_sm_r Z z)
              (tr_arith_fin_place_res_prime (k:K ring) v)) n`;
    `kappa * (&n * log (&(tr_arith_fin_place_res_prime (k:K ring) v)))`] THEN
  ASM_SIMP_TAC[beal_pc_val; RING_POW; RING_OF_NUM] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(SPEC `n:num` (MATCH_MP BEAL_SM_VAL_POW
      (CONJ th (MATCH_MP BEAL_SM_VAL_P th))))) THEN
    REWRITE_TAC[REAL_MUL_AC];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    ASM_SIMP_TAC[GSYM RING_OF_NUM_EXP; GSYM BEAL_JETS_RED_MK_EQ_ZERO]]);;

type_invention_error := false;;
