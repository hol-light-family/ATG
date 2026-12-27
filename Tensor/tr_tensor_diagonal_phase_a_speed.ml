(* ------------------------------------------------------------------------- *)
(* Local descriptions through mesoscopic certification: a fast loom (small   *)
(* charge dimension, a fast row codec, cheap test, mark, label, weight,      *)
(* exponent and charges) and a regular loom give, with a mesoscopic scheme,  *)
(* a soup with the phase A bounds (tr_tensor_diagonal_soup_small_a,          *)
(* tr_tensor_diagonal_soup_fast_a) and the same value                        *)
(* (TR_TENSOR_DIAGONAL_LOOM_EXISTS_SOUP).                                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_phase_a_loom.ml,       *)
(* Tensor/tr_tensor_diagonal_soup_fast.ml and                                *)
(* Tensor/tr_tensor_diagonal_meso_spec.ml):                                  *)
(* - A fast loom is the predicate tr_tensor_diagonal_loom_fast s L rowc on a *)
(*   loom and a codec triple of its labels                                   *)
(*   (Tensor/tr_tensor_diagonal_dsl.ml) with any bit type; it includes the   *)
(*   validity of the codec and that its domain is the label set of the loom. *)
(*   Derivations take the codec domain as carrier (the environments of the   *)
(*   labels for the test); charge digits and bounds quantify over the charge *)
(*   dimensions of the loom. The bounds on the exponent and the charges are  *)
(*   bounds on the integer abs.                                              *)
(* - TR_TENSOR_DIAGONAL_LOOM_EXISTS_SOUP assumes the validity of the scale   *)
(*   and of the loom. The existence of a mesoscopic scheme is no hypothesis: *)
(*   the proof cites TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MESO, for which this  *)
(*   file needs Tensor/tr_tensor_diagonal_separator_meso.ml. The theorem     *)
(*   provides a soup with rows, coordinates and keys in num (the form used   *)
(*   in Tensor/tr_tensor_diagonal_phase_a.ml,                                *)
(*   Tensor/tr_tensor_diagonal_phase_b_output.ml and                         *)
(*   Tensor/tr_tensor_diagonal_host_simulate.ml), with equal value at every  *)
(*   input. The cut soup tr_tensor_diagonal_loom_cut_params_soup lives at    *)
(*   product types; the transport is TR_TENSOR_DIAGONAL_SOUP_TO_NUM (also    *)
(*   used in Tensor/tr_tensor_diagonal_phase_b_output.ml).                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_loom.ml";;
needs "Tensor/tr_tensor_diagonal_separator_meso.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_tensor_diagonal_scale_loom_budget = new_definition
 `tr_tensor_diagonal_scale_loom_budget s = tr_tensor_diagonal_scale_B s (10 EXP 20)`;;

(* ------------------------------------------------------------------------- *)
(* Transport of soups to rows, coordinates and keys in num.                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EXISTS_TAB = prove
 (`!(m:A->num).
     FINITE (tr_tensor_diagonal_msupp m)
     ==> ?Ix:num->bool f. FINITE Ix /\ (!i. i IN Ix ==> f i IN tr_tensor_diagonal_msupp m) /\
                          tr_tensor_diagonal_multiset_tab Ix f = m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_MMAP = prove
 (`!(f:A->B) m g.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_mmap f m) g = tr_tensor_diagonal_misum m (\x. g (f x))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MIPRODUCT_MMAP = prove
 (`!(f:A->B) m g.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_miproduct (tr_tensor_diagonal_mmap f m) g =
         tr_tensor_diagonal_miproduct m (\x. g (f x))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MCARD_MMAP = prove
 (`!(f:A->B) m.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_mmap f m) = tr_tensor_diagonal_mcard m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MSUPP_MMAP = prove
 (`!(f:A->B) m.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_msupp (tr_tensor_diagonal_mmap f m) = IMAGE f (tr_tensor_diagonal_msupp m)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_GZIP_MMAP_SUPP);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_MMAP = prove
 (`!(f:A->B) (g:B->C) m.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_mmap g (tr_tensor_diagonal_mmap f m) = tr_tensor_diagonal_mmap (\x. g (f x)) m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_ID = prove
 (`!(f:A->A) m.
     (!x. x IN tr_tensor_diagonal_msupp m ==> f x = x) ==> tr_tensor_diagonal_mmap f m = m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_mmap; FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
  ASM_CASES_TAC `(m:A->num) y = 0` THENL
   [SUBGOAL_THEN `{x:A | ~(m x = 0) /\ (f:A->A) x = y} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[NSUM_CLAUSES]];
    SUBGOAL_THEN `{x:A | ~(m x = 0) /\ (f:A->A) x = y} = {y}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
      REWRITE_TAC[NSUM_SING]]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MFILTER_MMAP = prove
 (`!(P:B->bool) (f:A->B) m.
     tr_tensor_diagonal_mfilter P (tr_tensor_diagonal_mmap f m) =
     tr_tensor_diagonal_mmap f (tr_tensor_diagonal_mfilter (\x. P (f x)) m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_mfilter; tr_tensor_diagonal_mmap; FUN_EQ_THM] THEN
  X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(P:B->bool) y` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NSUM_EQ_GENERAL THEN EXISTS_TAC `\x:A. x` THEN ASM_SMT_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MFILTER_CONG = prove
 (`!(P:A->bool) Q m.
     (!x. x IN tr_tensor_diagonal_msupp m ==> (P x <=> Q x))
     ==> tr_tensor_diagonal_mfilter P m = tr_tensor_diagonal_mfilter Q m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_mfilter; FUN_EQ_THM]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MEMPTY_IFF = prove
 (`!m:A->num. m = tr_tensor_diagonal_mempty <=> tr_tensor_diagonal_msupp m = {}`,
  REWRITE_TAC[tr_tensor_diagonal_mempty; tr_tensor_diagonal_msupp; FUN_EQ_THM; EXTENSION; IN_ELIM_THM;
              NOT_IN_EMPTY]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_EMPTY = prove
 (`!(f:A->B) m.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> (tr_tensor_diagonal_mmap f m = tr_tensor_diagonal_mempty <=> m = tr_tensor_diagonal_mempty)`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MEMPTY_IFF; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MSUPP_MMAP;
      IMAGE_EQ_EMPTY]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_EQ = prove
 (`!(m:A->num) f g.
     (!x. x IN tr_tensor_diagonal_msupp m ==> f x = g x)
     ==> tr_tensor_diagonal_misum m f = tr_tensor_diagonal_misum m g`,
  ASM_SMT_TAC[tr_tensor_diagonal_misum; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MIPRODUCT_EQ = prove
 (`!(m:A->num) f g.
     (!x. x IN tr_tensor_diagonal_msupp m ==> f x = g x)
     ==> tr_tensor_diagonal_miproduct m f = tr_tensor_diagonal_miproduct m g`,
  ASM_SMT_TAC[tr_tensor_diagonal_miproduct; IPRODUCT_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_PULL_ID = prove
 (`!S:(A->bool)->bool. tr_tensor_diagonal_signals_pull S (\x. x) = S`,
  REWRITE_TAC[tr_tensor_diagonal_signals_pull; o_DEF; ETA_AX; IMAGE_ID]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_VANISH = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q.
     tr_tensor_diagonal_codec_emits c w U S k q
     ==> !t y. t IN U /\ ~(y IN tr_tensor_diagonal_codec_dom c) ==> q t y = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_post_at] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_TRANSPORT = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) (V:Y->bool) S k (q:X->C->int) (q':Y->D->int)
    (f:Y->X) (eC:C->D) (dC:D->C) (Dm:D->bool).
     tr_tensor_diagonal_codec_emits c w U S k q /\
     (!t. t IN V ==> f t IN U) /\
     (!x. x IN tr_tensor_diagonal_codec_dom c ==> eC x IN Dm /\ dC (eC x) = x) /\
     (!y. y IN Dm ==> dC y IN tr_tensor_diagonal_codec_dom c /\ eC (dC y) = y) /\
     (!t y. t IN V /\ y IN Dm ==> q' t y = q (f t) (dC y)) /\
     (!t y. t IN V /\ ~(y IN Dm) ==> q' t y = &0)
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_restrict c dC Dm) w V
           (tr_tensor_diagonal_signals_pull S f) k q'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `\i:num t:Y. (eC:C->D) ((dst:num->X->C) i ((f:Y->X) t))`;
                        `\i:num t:Y. (amount:num->X->int) i ((f:Y->X) t)`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_RESTRICT_IFF; tr_tensor_diagonal_codec_restrict;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) IN Ix`)) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
      EXISTS_TAC `\t:Y. (dst:num->X->C) i ((f:Y->X) t)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PULL THEN EXISTS_TAC `U:X->bool` THEN
        ASM_REWRITE_TAC[ETA_AX];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_PULL THEN EXISTS_TAC `U:X->bool` THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ASM_SIMP_TAC[];
    X_GEN_TAC `t:Y` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:D` THEN
    ASM_CASES_TAC `(y:D) IN Dm` THEN ASM_SIMP_TAC[] THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_post_at] THEN ASM_SMT_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_post_at] THEN ASM_SMT_TAC[]]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_DOM_RESTRICT = prove
 (`!(c:diagonal_codec) (f:C->A) Y.
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_restrict c f Y) = Y`,
  REWRITE_TAC[tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_TRANSPORT = prove
 (`!s (A:diagonal_soup) (B:(S,D,L)tr_tensor_diagonal_soup)
    (eR:R->S) (dR:S->R) (eC:C->D) (dC:D->C) (eK:K->L) (dK:L->K) w k.
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> eR r IN tr_tensor_diagonal_soup_Row B /\ dR (eR r) = r) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B ==> dR r IN tr_tensor_diagonal_soup_Row A /\ eR (dR r) = r) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord A ==> eC c IN tr_tensor_diagonal_soup_Coord B /\ dC (eC c) = c)
         /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B ==> dC c IN tr_tensor_diagonal_soup_Coord A /\ eC (dC c) = c)
         /\
     (!x. x IN tr_tensor_diagonal_soup_Key A ==> eK x IN tr_tensor_diagonal_soup_Key B /\ dK (eK x) = x) /\
     (!x. x IN tr_tensor_diagonal_soup_Key B ==> dK x IN tr_tensor_diagonal_soup_Key A /\ eK (dK x) = x) /\
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> tr_tensor_diagonal_soup_key A r IN
         tr_tensor_diagonal_soup_Key A) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B
          ==> tr_tensor_diagonal_soup_key B r = eK (tr_tensor_diagonal_soup_key A (dR r))) /\
     (!r c. r IN tr_tensor_diagonal_soup_Row B /\ c IN tr_tensor_diagonal_soup_Coord B
            ==> tr_tensor_diagonal_soup_charge B r c = tr_tensor_diagonal_soup_charge A (dR r) (dC c)) /\
     (!a b c. c IN tr_tensor_diagonal_soup_Coord B
              ==> tr_tensor_diagonal_soup_ext_charge B a b c = tr_tensor_diagonal_soup_ext_charge A a b (dC
                  c)) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B
          ==> tr_tensor_diagonal_soup_threshold B c = tr_tensor_diagonal_soup_threshold A (dC c)) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B
          ==> tr_tensor_diagonal_soup_weight B r = tr_tensor_diagonal_soup_weight A (dR r) /\
              tr_tensor_diagonal_soup_exp B r = tr_tensor_diagonal_soup_exp A (dR r)) /\
     ((!r c. r IN tr_tensor_diagonal_soup_Row A /\ ~(c IN tr_tensor_diagonal_soup_Coord A)
             ==> tr_tensor_diagonal_soup_charge A r c = &0)
      ==> (!r c. r IN tr_tensor_diagonal_soup_Row B /\ ~(c IN tr_tensor_diagonal_soup_Coord B)
                 ==> tr_tensor_diagonal_soup_charge B r c = &0)) /\
     ((!p c. p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\
             ~(c IN tr_tensor_diagonal_soup_Coord A)
             ==> tr_tensor_diagonal_soup_ext_charge A (FST p) (SND p) c = &0)
      ==> (!p c. p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\
                 ~(c IN tr_tensor_diagonal_soup_Coord B)
                 ==> tr_tensor_diagonal_soup_ext_charge B (FST p) (SND p) c = &0)) /\
     tr_tensor_diagonal_soup_fast s A w k
     ==> tr_tensor_diagonal_soup_fast s B w k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rA") (CONJUNCTS_THEN2 (LABEL_TAC "rB") (CONJUNCTS_THEN2
    (LABEL_TAC "cA") (CONJUNCTS_THEN2 (LABEL_TAC "cB") (CONJUNCTS_THEN2 (LABEL_TAC "kA")
    (CONJUNCTS_THEN2 (LABEL_TAC "kB") (CONJUNCTS_THEN2 (LABEL_TAC "keyA") (CONJUNCTS_THEN2
    (LABEL_TAC "keyB") (CONJUNCTS_THEN2 (LABEL_TAC "ch") (CONJUNCTS_THEN2 (LABEL_TAC "xc")
    (CONJUNCTS_THEN2 (LABEL_TAC "th") (CONJUNCTS_THEN2 (LABEL_TAC "wx") (CONJUNCTS_THEN2 (LABEL_TAC
    "vch") (CONJUNCTS_THEN2 (LABEL_TAC "vxc") (LABEL_TAC "fastA"))))))))))))))) THEN
  USE_THEN "fastA" (X_CHOOSE_THEN `rowc:(R->bool)#(num->bool)#(R->num->bool)` (X_CHOOSE_THEN
    `keyc:(K->bool)#(num->bool)#(K->num->bool)` (X_CHOOSE_THEN
    `coordc:(C->bool)#(num->bool)#(C->num->bool)` MP_TAC)) o
    REWRITE_RULE[tr_tensor_diagonal_soup_fast]) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_fast_data] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rowv") (CONJUNCTS_THEN2 (LABEL_TAC "rowd")
    (CONJUNCTS_THEN2 (LABEL_TAC "keyv") (CONJUNCTS_THEN2 (LABEL_TAC "keyd") (CONJUNCTS_THEN2
    (LABEL_TAC "coordv") (CONJUNCTS_THEN2 (LABEL_TAC "coordd") (CONJUNCTS_THEN2 (LABEL_TAC "rowf")
    (CONJUNCTS_THEN2 (LABEL_TAC "keyf") (CONJUNCTS_THEN2 (LABEL_TAC "coordf") (CONJUNCTS_THEN2
    (LABEL_TAC "keye") (CONJUNCTS_THEN2 (LABEL_TAC "thb") (CONJUNCTS_THEN2 (LABEL_TAC "wtd")
    (CONJUNCTS_THEN2 (LABEL_TAC "expb") (CONJUNCTS_THEN2 (LABEL_TAC "expd") (CONJUNCTS_THEN2
    (LABEL_TAC "che") (LABEL_TAC "xce")))))))))))))))) THEN
  SUBGOAL_THEN `!r c. r IN tr_tensor_diagonal_soup_Row (B:(S,D,L)tr_tensor_diagonal_soup) /\ ~(c IN
    tr_tensor_diagonal_soup_Coord B) ==> tr_tensor_diagonal_soup_charge B r c = &0` (LABEL_TAC "vB")
    THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_VANISH]; ALL_TAC] THEN
  SUBGOAL_THEN `!p c. p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\
    ~(c IN tr_tensor_diagonal_soup_Coord (B:(S,D,L)tr_tensor_diagonal_soup)) ==>
    tr_tensor_diagonal_soup_ext_charge B (FST p) (SND p) c = &0` (LABEL_TAC "vxB") THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_VANISH]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_fast] THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_codec_restrict
    (rowc:(R->bool)#(num->bool)#(R->num->bool)) (dR:S->R) (tr_tensor_diagonal_soup_Row
    (B:(S,D,L)tr_tensor_diagonal_soup))`; `tr_tensor_diagonal_codec_restrict
    (keyc:(K->bool)#(num->bool)#(K->num->bool)) (dK:L->K) (tr_tensor_diagonal_soup_Key
    (B:(S,D,L)tr_tensor_diagonal_soup))`; `tr_tensor_diagonal_codec_restrict
    (coordc:(C->bool)#(num->bool)#(C->num->bool)) (dC:D->C) (tr_tensor_diagonal_soup_Coord
    (B:(S,D,L)tr_tensor_diagonal_soup))`] THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_fast_data; TR_TENSOR_DIAGONAL_MESO_RESTRICT_SRC;
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_DOM_RESTRICT] THEN
  REPEAT CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_RESTRICT THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rB" (fun th0 -> MESON_TAC[th0]); MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_RESTRICT THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "kB" (fun th0 -> MESON_TAC[th0]); MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_RESTRICT THEN ASM_REWRITE_TAC[] THEN USE_THEN "cB" (fun th0 ->
    MESON_TAC[th0]); ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_RESTRICT_IFF] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC `\t:S. tr_tensor_diagonal_soup_key
    (A:diagonal_soup) ((dR:S->R) t)` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_PULL THEN ASM_SMT_TAC[ETA_AX];
      USE_THEN "rB" (fun th0 -> USE_THEN "kA" (fun th1 -> USE_THEN "keyA" (fun th2 ->
    USE_THEN "keyB" (fun th3 -> MESON_TAC[th0; th1; th2; th3]))))]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\t:D. tr_tensor_diagonal_soup_threshold
    (A:diagonal_soup) ((dC:D->C) t)` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_BIT_PULL THEN ASM_SMT_TAC[ETA_AX];
      USE_THEN "th" (fun th0 -> MESON_TAC[th0])]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN EXISTS_TAC `\t:S. tr_tensor_diagonal_soup_weight
    (A:diagonal_soup) ((dR:S->R) t)` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_PULL THEN ASM_SMT_TAC[ETA_AX];
      USE_THEN "wx" (fun th0 -> MESON_TAC[th0])]; USE_THEN "rB" (fun th0 -> USE_THEN
    "wx" (fun th1 -> USE_THEN "expb" (fun th2 -> MESON_TAC[th0; th1; th2]))); MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN EXISTS_TAC `\t:S. tr_tensor_diagonal_soup_exp
    (A:diagonal_soup) ((dR:S->R) t)` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_PULL THEN ASM_SMT_TAC[ETA_AX];
      USE_THEN "wx" (fun th0 -> MESON_TAC[th0])]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_TRANSPORT THEN ASM_SMT_TAC[]; MP_TAC(ISPECL
    [`(coordc:(C->bool)#(num->bool)#(C->num->bool))`; `w:num`; `tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_soup_input_codec s)`; `tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_soup_input_codec s)`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_soup_input_codec s)`; `k:num`; `\p:(num->bool)#bool.
    tr_tensor_diagonal_soup_ext_charge (A:diagonal_soup) (FST p) (SND p)`;
    `\p:(num->bool)#bool. tr_tensor_diagonal_soup_ext_charge (B:(S,D,L)tr_tensor_diagonal_soup) (FST
    p) (SND p)`; `\p:(num->bool)#bool. p`; `eC:C->D`; `dC:D->C`; `tr_tensor_diagonal_soup_Coord
    (B:(S,D,L)tr_tensor_diagonal_soup)`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_TRANSPORT) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_PULL_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_TRANSPORT = prove
 (`!s (A:diagonal_soup) (B:(S,D,L)tr_tensor_diagonal_soup)
    (eR:R->S) (dR:S->R) (eC:C->D) (dC:D->C) x m.
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> eR r IN tr_tensor_diagonal_soup_Row B /\ dR (eR r) = r) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B ==> dR r IN tr_tensor_diagonal_soup_Row A /\ eR (dR r) = r) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord A ==> eC c IN tr_tensor_diagonal_soup_Coord B /\ dC (eC c) = c)
         /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B ==> dC c IN tr_tensor_diagonal_soup_Coord A /\ eC (dC c) = c)
         /\
     (!r c. r IN tr_tensor_diagonal_soup_Row B /\ c IN tr_tensor_diagonal_soup_Coord B
            ==> tr_tensor_diagonal_soup_charge B r c = tr_tensor_diagonal_soup_charge A (dR r) (dC c)) /\
     (!a b c. c IN tr_tensor_diagonal_soup_Coord B
              ==> tr_tensor_diagonal_soup_ext_charge B a b c = tr_tensor_diagonal_soup_ext_charge A a b (dC
                  c)) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B
          ==> tr_tensor_diagonal_soup_threshold B c = tr_tensor_diagonal_soup_threshold A (dC c)) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B
          ==> tr_tensor_diagonal_soup_weight B r = tr_tensor_diagonal_soup_weight A (dR r) /\
              tr_tensor_diagonal_soup_exp B r = tr_tensor_diagonal_soup_exp A (dR r)) /\
     tr_tensor_diagonal_soup_cap B = tr_tensor_diagonal_soup_cap A /\
     FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET tr_tensor_diagonal_soup_Row A
     ==> (tr_tensor_diagonal_soup_valid s B x (tr_tensor_diagonal_mmap eR m) <=> tr_tensor_diagonal_soup_valid
         s A x m) /\
         tr_tensor_diagonal_soup_term B (tr_tensor_diagonal_mmap eR m) = tr_tensor_diagonal_soup_term A m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rA") (CONJUNCTS_THEN2 (LABEL_TAC "rB") (CONJUNCTS_THEN2
    (LABEL_TAC "cA") (CONJUNCTS_THEN2 (LABEL_TAC "cB") (CONJUNCTS_THEN2 (LABEL_TAC "ch")
    (CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2 (LABEL_TAC "th") (CONJUNCTS_THEN2 (LABEL_TAC
    "wx") (CONJUNCTS_THEN2 (LABEL_TAC "cap") (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC
    "sub"))))))))))) THEN
  USE_THEN "fin" (fun fth -> USE_THEN "sub" (fun sth -> ASSUME_TAC(REWRITE_RULE[GSYM
    tr_tensor_diagonal_multiset] (CONJ fth sth)))) THEN
  SUBGOAL_THEN `!r. r IN tr_tensor_diagonal_msupp m ==> r IN tr_tensor_diagonal_soup_Row
    (A:diagonal_soup)` (LABEL_TAC "insupp") THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC]
    THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row
    (B:(S,D,L)tr_tensor_diagonal_soup)) (tr_tensor_diagonal_mmap (eR:R->S) m)` ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_MMAP_MULTISET]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_soup_exp
    (B:(S,D,L)tr_tensor_diagonal_soup) ((eR:R->S) r)) = tr_tensor_diagonal_misum m
    (tr_tensor_diagonal_soup_exp (A:diagonal_soup)) /\ tr_tensor_diagonal_miproduct
    m (\r. tr_tensor_diagonal_soup_weight B (eR r)) = tr_tensor_diagonal_miproduct m
    (tr_tensor_diagonal_soup_weight A)` (LABEL_TAC "ew") THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_EQ;
      TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MIPRODUCT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN tr_tensor_diagonal_soup_Coord (A:diagonal_soup) ==>
    tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_soup_charge
    (B:(S,D,L)tr_tensor_diagonal_soup) ((eR:R->S) r) ((eC:C->D) c)) = tr_tensor_diagonal_misum m
    (\r. tr_tensor_diagonal_soup_charge A r c) /\ isum (tr_tensor_diagonal_scale_pid s) (\p.
    tr_tensor_diagonal_soup_ext_charge B p (x p) (eC c)) = isum (tr_tensor_diagonal_scale_pid s)
    (\p. tr_tensor_diagonal_soup_ext_charge A p (x p) c) /\ tr_tensor_diagonal_soup_threshold B (eC
    c) = tr_tensor_diagonal_soup_threshold A c` (LABEL_TAC "chg") THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_EQ; ISUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_soup_Coord (B:(S,D,L)tr_tensor_diagonal_soup) = IMAGE (eC:C->D)
    (tr_tensor_diagonal_soup_Coord (A:diagonal_soup))` ASSUME_TAC THENL
    [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_soup_exponent;
    tr_tensor_diagonal_soup_charges; tr_tensor_diagonal_soup_term; tr_tensor_diagonal_soup_weights;
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_MMAP; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MIPRODUCT_MMAP;
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MCARD_MMAP; FORALL_IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_PREIMAGE = prove
 (`!s (A:diagonal_soup) (B:(S,D,L)tr_tensor_diagonal_soup)
    (eR:R->S) (dR:S->R) (eC:C->D) (dC:D->C) x m.
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> eR r IN tr_tensor_diagonal_soup_Row B /\ dR (eR r) = r) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B ==> dR r IN tr_tensor_diagonal_soup_Row A /\ eR (dR r) = r) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord A ==> eC c IN tr_tensor_diagonal_soup_Coord B /\ dC (eC c) = c)
         /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B ==> dC c IN tr_tensor_diagonal_soup_Coord A /\ eC (dC c) = c)
         /\
     (!r c. r IN tr_tensor_diagonal_soup_Row B /\ c IN tr_tensor_diagonal_soup_Coord B
            ==> tr_tensor_diagonal_soup_charge B r c = tr_tensor_diagonal_soup_charge A (dR r) (dC c)) /\
     (!a b c. c IN tr_tensor_diagonal_soup_Coord B
              ==> tr_tensor_diagonal_soup_ext_charge B a b c = tr_tensor_diagonal_soup_ext_charge A a b (dC
                  c)) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B
          ==> tr_tensor_diagonal_soup_threshold B c = tr_tensor_diagonal_soup_threshold A (dC c)) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B
          ==> tr_tensor_diagonal_soup_weight B r = tr_tensor_diagonal_soup_weight A (dR r) /\
              tr_tensor_diagonal_soup_exp B r = tr_tensor_diagonal_soup_exp A (dR r)) /\
     tr_tensor_diagonal_soup_cap B = tr_tensor_diagonal_soup_cap A /\
     tr_tensor_diagonal_soup_valid s B x m
     ==> ?n. FINITE (tr_tensor_diagonal_msupp n) /\ tr_tensor_diagonal_msupp n SUBSET
         tr_tensor_diagonal_soup_Row A /\
             m = tr_tensor_diagonal_mmap eR n /\ tr_tensor_diagonal_soup_valid s A x n`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MP_TAC th THEN ASSUME_TAC th) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rA") (CONJUNCTS_THEN2 (LABEL_TAC "rB") (CONJUNCTS_THEN2 (LABEL_TAC
      "cA") (CONJUNCTS_THEN2 (LABEL_TAC "cB") (CONJUNCTS_THEN2 (LABEL_TAC "ch") (CONJUNCTS_THEN2 (LABEL_TAC
      "xc") (CONJUNCTS_THEN2 (LABEL_TAC "th") (CONJUNCTS_THEN2 (LABEL_TAC "wx") (CONJUNCTS_THEN2 (LABEL_TAC
      "cap") (LABEL_TAC "valid")))))))))) THEN
  USE_THEN "valid" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_soup_valid;
      tr_tensor_diagonal_multiset]) THEN
  EXISTS_TAC `tr_tensor_diagonal_mmap (dR:S->R) m` THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_mmap (dR:S->R) m)) /\
                tr_tensor_diagonal_msupp (tr_tensor_diagonal_mmap dR m) SUBSET
                tr_tensor_diagonal_soup_Row (A:diagonal_soup)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MSUPP_MMAP; FINITE_IMAGE; SUBSET;
      FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_mmap (eR:R->S) (tr_tensor_diagonal_mmap (dR:S->R) m) = m` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_MMAP;
     TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
      `B:(S,D,L)tr_tensor_diagonal_soup`;
                 `eR:R->S`; `dR:S->R`; `eC:C->D`; `dC:D->C`; `x:(num->bool)->bool`;
                 `tr_tensor_diagonal_mmap (dR:S->R) m`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_TRANSPORT = prove
 (`!(A:diagonal_soup) (B:(S,D,L)tr_tensor_diagonal_soup) (eR:R->S) (dR:S->R) (eK:K->L)
     (dK:L->K) m k.
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> eR r IN tr_tensor_diagonal_soup_Row B /\ dR (eR r) = r) /\
     (!x. x IN tr_tensor_diagonal_soup_Key A ==> eK x IN tr_tensor_diagonal_soup_Key B /\ dK (eK x) = x) /\
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> tr_tensor_diagonal_soup_key A r IN
         tr_tensor_diagonal_soup_Key A) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B
          ==> tr_tensor_diagonal_soup_key B r = eK (tr_tensor_diagonal_soup_key A (dR r))) /\
     FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET tr_tensor_diagonal_soup_Row A /\
     k IN tr_tensor_diagonal_soup_Key A
     ==> tr_tensor_diagonal_soup_group B (tr_tensor_diagonal_mmap eR m) (eK k) =
         tr_tensor_diagonal_mmap eR (tr_tensor_diagonal_soup_group A m k)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rA") (CONJUNCTS_THEN2 (LABEL_TAC "kA")
      (CONJUNCTS_THEN2 (LABEL_TAC "keyA") (CONJUNCTS_THEN2 (LABEL_TAC "keyB") (CONJUNCTS_THEN2 (LABEL_TAC
      "fin") (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "kin"))))))) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_group; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MFILTER_MMAP] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MFILTER_CONG]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CHARGES_TRANSPORT = prove
 (`!(A:diagonal_soup) (B:(S,D,L)tr_tensor_diagonal_soup) (eR:R->S) (dR:S->R) (eC:C->D)
     (dC:D->C) m c.
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> eR r IN tr_tensor_diagonal_soup_Row B /\ dR (eR r) = r) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord A ==> eC c IN tr_tensor_diagonal_soup_Coord B /\ dC (eC c) = c)
         /\
     (!r c. r IN tr_tensor_diagonal_soup_Row B /\ c IN tr_tensor_diagonal_soup_Coord B
            ==> tr_tensor_diagonal_soup_charge B r c = tr_tensor_diagonal_soup_charge A (dR r) (dC c)) /\
     FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET tr_tensor_diagonal_soup_Row A /\
     c IN tr_tensor_diagonal_soup_Coord A
     ==> tr_tensor_diagonal_soup_charges B (tr_tensor_diagonal_mmap eR m) (eC c) =
         tr_tensor_diagonal_soup_charges A m c`,
  ASM_SMT_TAC[tr_tensor_diagonal_soup_charges; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_MMAP;
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_SPARSITY_TRANSPORT = prove
 (`!(A:diagonal_soup) (B:(S,D,L)tr_tensor_diagonal_soup) (eR:R->S) (dR:S->R) (eC:C->D)
     (dC:D->C)
    (eK:K->L) (dK:L->K) m.
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> eR r IN tr_tensor_diagonal_soup_Row B /\ dR (eR r) = r) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B ==> dR r IN tr_tensor_diagonal_soup_Row A /\ eR (dR r) = r) /\
     (!c. c IN tr_tensor_diagonal_soup_Coord A ==> eC c IN tr_tensor_diagonal_soup_Coord B /\ dC (eC c) = c)
         /\
     (!c. c IN tr_tensor_diagonal_soup_Coord B ==> dC c IN tr_tensor_diagonal_soup_Coord A /\ eC (dC c) = c)
         /\
     (!x. x IN tr_tensor_diagonal_soup_Key A ==> eK x IN tr_tensor_diagonal_soup_Key B /\ dK (eK x) = x) /\
     (!x. x IN tr_tensor_diagonal_soup_Key B ==> dK x IN tr_tensor_diagonal_soup_Key A /\ eK (dK x) = x) /\
     (!r. r IN tr_tensor_diagonal_soup_Row A ==> tr_tensor_diagonal_soup_key A r IN
         tr_tensor_diagonal_soup_Key A) /\
     (!r. r IN tr_tensor_diagonal_soup_Row B
          ==> tr_tensor_diagonal_soup_key B r = eK (tr_tensor_diagonal_soup_key A (dR r))) /\
     (!r c. r IN tr_tensor_diagonal_soup_Row B /\ c IN tr_tensor_diagonal_soup_Coord B
            ==> tr_tensor_diagonal_soup_charge B r c = tr_tensor_diagonal_soup_charge A (dR r) (dC c)) /\
     FINITE (tr_tensor_diagonal_soup_Coord A) /\
     FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET tr_tensor_diagonal_soup_Row A
     ==> tr_tensor_diagonal_soup_sparsity B (tr_tensor_diagonal_mmap eR m) = tr_tensor_diagonal_soup_sparsity
         A m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rA") (CONJUNCTS_THEN2 (LABEL_TAC "rB") (CONJUNCTS_THEN2
    (LABEL_TAC "cA") (CONJUNCTS_THEN2 (LABEL_TAC "cB") (CONJUNCTS_THEN2 (LABEL_TAC "kA")
    (CONJUNCTS_THEN2 (LABEL_TAC "kB") (CONJUNCTS_THEN2 (LABEL_TAC "keyA") (CONJUNCTS_THEN2
    (LABEL_TAC "keyB") (CONJUNCTS_THEN2 (LABEL_TAC "ch") (CONJUNCTS_THEN2 (LABEL_TAC "finC")
    (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "sub")))))))))))) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_sparsity] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_soup_Key (B:(S,D,L)tr_tensor_diagonal_soup) = IMAGE (eK:K->L)
    (tr_tensor_diagonal_soup_Key (A:diagonal_soup))` SUBST1_TAC THENL
    [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `k:K` THEN
  DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `g = tr_tensor_diagonal_soup_group (A:diagonal_soup) m k` THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (g:R->num)) /\ tr_tensor_diagonal_msupp g SUBSET
    tr_tensor_diagonal_soup_Row (A:diagonal_soup)` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `tr_tensor_diagonal_msupp (g:R->num) SUBSET tr_tensor_diagonal_msupp (m:R->num)`
    ASSUME_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[tr_tensor_diagonal_soup_group;
    tr_tensor_diagonal_mfilter; tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[]; ASM_SMT_TAC[FINITE_SUBSET]]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_EMPTY] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `{c | c IN tr_tensor_diagonal_soup_Coord (B:(S,D,L)tr_tensor_diagonal_soup) /\
    ~(tr_tensor_diagonal_soup_charges B (tr_tensor_diagonal_mmap (eR:R->S) g) c = &0)} = IMAGE
    (eC:C->D) {c | c IN tr_tensor_diagonal_soup_Coord (A:diagonal_soup) /\
    ~(tr_tensor_diagonal_soup_charges A g c = &0)}` SUBST1_TAC THENL [SUBGOAL_THEN `!c. c IN
    tr_tensor_diagonal_soup_Coord (A:diagonal_soup) ==>
    tr_tensor_diagonal_soup_charges (B:(S,D,L)tr_tensor_diagonal_soup) (tr_tensor_diagonal_mmap
    (eR:R->S) g) ((eC:C->D) c) = tr_tensor_diagonal_soup_charges A g c` (LABEL_TAC "chs") THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CHARGES_TRANSPORT THEN
    EXISTS_TAC `dR:S->R` THEN EXISTS_TAC `dC:D->C` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_REWRITE_TAC[]]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ENC = prove
 (`!X:A->bool. FINITE X ==> ?(e:A->num) (d:num->A). !x. x IN X ==> d (e x) = x /\ 0 < e x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG) THEN
  ABBREV_TAC `e0 = @e:A->num. BIJ e X {i | i < CARD X}` THEN
  REWRITE_TAC[BIJ; INJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. SUC ((e0:A->num) x)`; `X:A->bool`] INJECTIVE_ON_LEFT_INVERSE) THEN
  ASM_REWRITE_TAC[SUC_INJ] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num->A`) THEN
  MAP_EVERY EXISTS_TAC [`\x:A. SUC ((e0:A->num) x)`; `d:num->A`] THEN
  ASM_SIMP_TAC[LT_0]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ROUNDTRIP = prove
 (`!(e:A->B) (d:B->A) X m.
     FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET X /\
     (!x. x IN X ==> d (e x) = x)
     ==> tr_tensor_diagonal_mmap d (tr_tensor_diagonal_mmap e m) = m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_MMAP] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MMAP_ID THEN ASM_MESON_TAC[SUBSET]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_SUPP = prove
 (`!s (S:diagonal_soup) x m.
     tr_tensor_diagonal_soup_valid s S x m
     ==> FINITE (tr_tensor_diagonal_msupp m) /\ tr_tensor_diagonal_msupp m SUBSET tr_tensor_diagonal_soup_Row
         S`,
  SIMP_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_SUPP = prove
 (`!(S:diagonal_soup) m k.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_soup_group S m k)) /\
         tr_tensor_diagonal_msupp (tr_tensor_diagonal_soup_group S m k) SUBSET tr_tensor_diagonal_msupp m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (tr_tensor_diagonal_soup_group (S:diagonal_soup) m
      k) SUBSET
                tr_tensor_diagonal_msupp m` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_soup_group; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_msupp; SUBSET;
                IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ASM_MESON_TAC[FINITE_SUBSET]]);;

let TR_TENSOR_DIAGONAL_SOUP_TO_NUM = prove
 (`!s (A:diagonal_soup).
     tr_tensor_diagonal_soup A
     ==> ?B:(num,num,num)tr_tensor_diagonal_soup.
           tr_tensor_diagonal_soup B /\
           (!x. tr_tensor_diagonal_soup_val s B x = tr_tensor_diagonal_soup_val s A x) /\
           (tr_tensor_diagonal_soup_small_a s B <=> tr_tensor_diagonal_soup_small_a s A) /\
           (tr_tensor_diagonal_soup_small_b s B <=> tr_tensor_diagonal_soup_small_b s A) /\
           (!w k. tr_tensor_diagonal_soup_fast s B w k <=> tr_tensor_diagonal_soup_fast s A w k)`,
  (REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_soup])) THEN
  (MP_TAC(ISPEC `tr_tensor_diagonal_soup_Row (A:diagonal_soup)`
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ENC) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
    `eR:R->num` (X_CHOOSE_THEN `dR:num->R` (LABEL_TAC "eR")))) THEN
  (MP_TAC(ISPEC `tr_tensor_diagonal_soup_Coord (A:diagonal_soup)`
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ENC) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
    `eC:C->num` (X_CHOOSE_THEN `dC:num->C` (LABEL_TAC "eC")))) THEN
  (FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ENC) THEN DISCH_THEN(X_CHOOSE_THEN
    `eK:K->num` (X_CHOOSE_THEN `dK:num->K` (LABEL_TAC "eK")))) THEN
  (ABBREV_TAC `B = tr_tensor_diagonal_mk_soup (IMAGE (eR:R->num) (tr_tensor_diagonal_soup_Row
    (A:diagonal_soup))) (IMAGE (eC:C->num) (tr_tensor_diagonal_soup_Coord A))
    (IMAGE (eK:K->num) (tr_tensor_diagonal_soup_Key A)) (\r c. (if c IN IMAGE eC
    (tr_tensor_diagonal_soup_Coord A) then tr_tensor_diagonal_soup_charge A ((dR:num->R) r)
    ((dC:num->C) c) else if c = 0 /\ (?c0. ~(c0 IN tr_tensor_diagonal_soup_Coord A) /\
    ~(tr_tensor_diagonal_soup_charge A (dR r) c0 = &0)) then &1 else &0)) (\a b c. (if c IN IMAGE eC
    (tr_tensor_diagonal_soup_Coord A) then tr_tensor_diagonal_soup_ext_charge A a b (dC c) else if c
    = 0 /\ (?c0. ~(c0 IN tr_tensor_diagonal_soup_Coord A) /\ ~(tr_tensor_diagonal_soup_ext_charge A
    a b c0 = &0)) then &1 else &0)) (\c. tr_tensor_diagonal_soup_threshold A (dC c)) (\r.
    tr_tensor_diagonal_soup_exp A (dR r)) (\r. tr_tensor_diagonal_soup_weight A (dR r))
    (tr_tensor_diagonal_soup_cap A) (\r. eK (tr_tensor_diagonal_soup_key A (dR r)))`) THEN
  (EXISTS_TAC `B:(num,num,num)tr_tensor_diagonal_soup`) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_soup_Row (B:(num,num,num)tr_tensor_diagonal_soup) = IMAGE
    (eR:R->num) (tr_tensor_diagonal_soup_Row (A:diagonal_soup)) /\
    tr_tensor_diagonal_soup_Coord B = IMAGE (eC:C->num) (tr_tensor_diagonal_soup_Coord A) /\
    tr_tensor_diagonal_soup_Key B = IMAGE (eK:K->num) (tr_tensor_diagonal_soup_Key A) /\ (!r c.
    tr_tensor_diagonal_soup_charge B r c = (if c IN IMAGE eC (tr_tensor_diagonal_soup_Coord A) then
    tr_tensor_diagonal_soup_charge A ((dR:num->R) r) ((dC:num->C) c) else if c = 0 /\ (?c0. ~(c0 IN
    tr_tensor_diagonal_soup_Coord A) /\ ~(tr_tensor_diagonal_soup_charge A (dR r) c0 = &0)) then &1
    else &0)) /\ (!a b c. tr_tensor_diagonal_soup_ext_charge B a b c = (if c IN IMAGE eC
    (tr_tensor_diagonal_soup_Coord A) then tr_tensor_diagonal_soup_ext_charge A a b (dC c) else if c
    = 0 /\ (?c0. ~(c0 IN tr_tensor_diagonal_soup_Coord A) /\ ~(tr_tensor_diagonal_soup_ext_charge A
    a b c0 = &0)) then &1 else &0)) /\ (!c. tr_tensor_diagonal_soup_threshold B c =
    tr_tensor_diagonal_soup_threshold A (dC c)) /\ (!r. tr_tensor_diagonal_soup_exp B r =
    tr_tensor_diagonal_soup_exp A (dR r)) /\ (!r. tr_tensor_diagonal_soup_weight B r =
    tr_tensor_diagonal_soup_weight A (dR r)) /\ tr_tensor_diagonal_soup_cap B =
    tr_tensor_diagonal_soup_cap A /\ (!r. tr_tensor_diagonal_soup_key B r = eK
    (tr_tensor_diagonal_soup_key A (dR r)))` (LABEL_TAC "acc") THENL [EXPAND_TAC "B" THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_Row; tr_tensor_diagonal_soup_Coord;
    tr_tensor_diagonal_soup_Key; tr_tensor_diagonal_soup_charge; tr_tensor_diagonal_soup_ext_charge;
    tr_tensor_diagonal_soup_threshold; tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_weight;
    tr_tensor_diagonal_soup_cap; tr_tensor_diagonal_soup_key]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(!r. r IN tr_tensor_diagonal_soup_Row (A:diagonal_soup) ==> eR r
    IN tr_tensor_diagonal_soup_Row (B:(num,num,num)tr_tensor_diagonal_soup) /\ dR (eR r) = r) /\
    (!r. r IN tr_tensor_diagonal_soup_Row B ==> dR r IN tr_tensor_diagonal_soup_Row A /\ eR (dR r) =
    r) /\ (!c. c IN tr_tensor_diagonal_soup_Coord A ==> eC c IN tr_tensor_diagonal_soup_Coord B /\
    dC (eC c) = c) /\ (!c. c IN tr_tensor_diagonal_soup_Coord B ==> dC c IN
    tr_tensor_diagonal_soup_Coord A /\ eC (dC c) = c) /\ (!x. x IN tr_tensor_diagonal_soup_Key A ==>
    eK x IN tr_tensor_diagonal_soup_Key B /\ dK (eK x) = x) /\ (!x. x IN tr_tensor_diagonal_soup_Key
    B ==> dK x IN tr_tensor_diagonal_soup_Key A /\ eK (dK x) = x) /\ (~(0 IN IMAGE eC
    (tr_tensor_diagonal_soup_Coord A)))` (CONJUNCTS_THEN2 (LABEL_TAC "rA") (CONJUNCTS_THEN2
    (LABEL_TAC "rB") (CONJUNCTS_THEN2 (LABEL_TAC "cA") (CONJUNCTS_THEN2 (LABEL_TAC "cB")
    (CONJUNCTS_THEN2 (LABEL_TAC "kA") (CONJUNCTS_THEN2 (LABEL_TAC "kB") (LABEL_TAC "z"))))))) THENL
    [ASM_REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THEN USE_THEN "eR" (fun t1 -> USE_THEN "eC" (fun
    t2 -> USE_THEN "eK" (fun t3 -> MESON_TAC[t1; t2; t3; LT_REFL]))); ALL_TAC]) THEN
  (SUBGOAL_THEN `!r. r IN tr_tensor_diagonal_soup_Row (A:diagonal_soup) ==>
    tr_tensor_diagonal_soup_key A r IN tr_tensor_diagonal_soup_Key A` (LABEL_TAC "keyA") THENL
    [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `(!r. r IN tr_tensor_diagonal_soup_Row (B:(num,num,num)tr_tensor_diagonal_soup) ==>
    tr_tensor_diagonal_soup_key B r = eK (tr_tensor_diagonal_soup_key
    (A:diagonal_soup) (dR r))) /\ (!r c. r IN tr_tensor_diagonal_soup_Row B /\ c IN
    tr_tensor_diagonal_soup_Coord B ==> tr_tensor_diagonal_soup_charge B r c =
    tr_tensor_diagonal_soup_charge A (dR r) (dC c)) /\ (!a b c. c IN tr_tensor_diagonal_soup_Coord B
    ==> tr_tensor_diagonal_soup_ext_charge B a b c = tr_tensor_diagonal_soup_ext_charge A a b (dC
    c)) /\ (!c. c IN tr_tensor_diagonal_soup_Coord B ==> (tr_tensor_diagonal_soup_threshold B c <=>
    tr_tensor_diagonal_soup_threshold A (dC c))) /\ (!r. r IN tr_tensor_diagonal_soup_Row B ==>
    tr_tensor_diagonal_soup_weight B r = tr_tensor_diagonal_soup_weight A (dR r) /\
    tr_tensor_diagonal_soup_exp B r = tr_tensor_diagonal_soup_exp A (dR r)) /\
    (tr_tensor_diagonal_soup_cap B = tr_tensor_diagonal_soup_cap A)` (CONJUNCTS_THEN2 (LABEL_TAC
    "keyB") (CONJUNCTS_THEN2 (LABEL_TAC "ch") (CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2
    (LABEL_TAC "th") (CONJUNCTS_THEN2 (LABEL_TAC "wx") (LABEL_TAC "cap")))))) THENL [ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(!r. r IN tr_tensor_diagonal_soup_Row (B:(num,num,num)tr_tensor_diagonal_soup) ==>
    tr_tensor_diagonal_soup_key B r IN tr_tensor_diagonal_soup_Key B) /\ (!r. r IN
    tr_tensor_diagonal_soup_Row (A:diagonal_soup) ==> tr_tensor_diagonal_soup_key A
    r = dK (tr_tensor_diagonal_soup_key B (eR r))) /\ (!r c. r IN tr_tensor_diagonal_soup_Row A /\ c
    IN tr_tensor_diagonal_soup_Coord A ==> tr_tensor_diagonal_soup_charge A r c =
    tr_tensor_diagonal_soup_charge B (eR r) (eC c)) /\ (!a b c. c IN tr_tensor_diagonal_soup_Coord A
    ==> tr_tensor_diagonal_soup_ext_charge A a b c = tr_tensor_diagonal_soup_ext_charge B a b (eC
    c)) /\ (!c. c IN tr_tensor_diagonal_soup_Coord A ==> (tr_tensor_diagonal_soup_threshold A c <=>
    tr_tensor_diagonal_soup_threshold B (eC c))) /\ (!r. r IN tr_tensor_diagonal_soup_Row A ==>
    tr_tensor_diagonal_soup_weight A r = tr_tensor_diagonal_soup_weight B (eR r) /\
    tr_tensor_diagonal_soup_exp A r = tr_tensor_diagonal_soup_exp B (eR r))` (CONJUNCTS_THEN2
    (LABEL_TAC "keyA2") (CONJUNCTS_THEN2 (LABEL_TAC "keyB2") (CONJUNCTS_THEN2 (LABEL_TAC "ch2")
    (CONJUNCTS_THEN2 (LABEL_TAC "xc2") (CONJUNCTS_THEN2 (LABEL_TAC "th2") (LABEL_TAC "wx2"))))))
    THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(!r c. r IN tr_tensor_diagonal_soup_Row (A:diagonal_soup) /\ ~(c
    IN tr_tensor_diagonal_soup_Coord A) ==> tr_tensor_diagonal_soup_charge A r c = &0) ==> (!r c. r
    IN tr_tensor_diagonal_soup_Row (B:(num,num,num)tr_tensor_diagonal_soup) /\ ~(c IN
    tr_tensor_diagonal_soup_Coord B) ==> tr_tensor_diagonal_soup_charge B r c = &0)` (LABEL_TAC
    "v1") THENL [ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(!p c. p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\
    ~(c IN tr_tensor_diagonal_soup_Coord (A:diagonal_soup)) ==>
    tr_tensor_diagonal_soup_ext_charge A (FST p) (SND p) c = &0) ==> (!p c. p IN
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\ ~(c IN
    tr_tensor_diagonal_soup_Coord (B:(num,num,num)tr_tensor_diagonal_soup)) ==>
    tr_tensor_diagonal_soup_ext_charge B (FST p) (SND p) c = &0)` (LABEL_TAC "v2") THENL
    [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(!r c. r IN tr_tensor_diagonal_soup_Row (B:(num,num,num)tr_tensor_diagonal_soup) /\
    ~(c IN tr_tensor_diagonal_soup_Coord B) ==> tr_tensor_diagonal_soup_charge B r c = &0) ==> (!r
    c. r IN tr_tensor_diagonal_soup_Row (A:diagonal_soup) /\ ~(c IN
    tr_tensor_diagonal_soup_Coord A) ==> tr_tensor_diagonal_soup_charge A r c = &0)` (LABEL_TAC
    "v3") THENL [DISCH_THEN(LABEL_TAC "bv") THEN REPEAT GEN_TAC THEN STRIP_TAC
    THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN USE_THEN "bv" (MP_TAC o SPECL
    [`(eR:R->num) r`; `0`]) THEN ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(!p c. p IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\
    ~(c IN tr_tensor_diagonal_soup_Coord (B:(num,num,num)tr_tensor_diagonal_soup)) ==>
    tr_tensor_diagonal_soup_ext_charge B (FST p) (SND p) c = &0) ==> (!p c. p IN
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) /\ ~(c IN
    tr_tensor_diagonal_soup_Coord (A:diagonal_soup)) ==>
    tr_tensor_diagonal_soup_ext_charge A (FST p) (SND p) c = &0)` (LABEL_TAC "v4") THENL
    [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_soup (B:(num,num,num)tr_tensor_diagonal_soup)` (LABEL_TAC
    "soupB") THENL [ASM_SMT_TAC[tr_tensor_diagonal_soup; FINITE_IMAGE];
    ALL_TAC]) THEN
  (REMOVE_THEN "acc" (K ALL_TAC)) THEN
  REPEAT CONJ_TAC THENL [(USE_THEN "soupB" ACCEPT_TAC); (X_GEN_TAC `x:(num->bool)->bool` THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_val; tr_tensor_diagonal_soup_config] THEN CONV_TAC SYM_CONV
    THEN MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_mmap
    (eR:R->num)`; `tr_tensor_diagonal_mmap (dR:num->R)`] THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC
    THENL [X_GEN_TAC `y:num->num` THEN DISCH_TAC THEN MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
    `A:diagonal_soup`; `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`;
    `dR:num->R`; `eC:C->num`; `dC:num->C`; `x:(num->bool)->bool`; `y:num->num`]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_PREIMAGE) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ROUNDTRIP]; X_GEN_TAC `m:R->num` THEN DISCH_TAC
    THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_SUPP) THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
    `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`; `dR:num->R`; `eC:C->num`; `dC:num->C`;
    `x:(num->bool)->bool`; `m:R->num`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_TRANSPORT) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_ROUNDTRIP]]);
      (ASM_REWRITE_TAC[tr_tensor_diagonal_soup_small_a] THEN
    MATCH_MP_TAC(TAUT `(b <=> b') /\ (c <=> c') ==> (a /\ b /\ c <=> a /\ b'
    /\ c')`) THEN CONJ_TAC THEN EQ_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN REPEAT STRIP_TAC THENL
    [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_SUPP) THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
    `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`; `dR:num->R`; `eC:C->num`; `dC:num->C`;
    `x:(num->bool)->bool`; `m:R->num`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_TRANSPORT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`A:diagonal_soup`; `B:(num,num,num)tr_tensor_diagonal_soup`;
    `eR:R->num`; `dR:num->R`; `eC:C->num`; `dC:num->C`; `eK:K->num`; `dK:num->K`; `m:R->num`]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_SPARSITY_TRANSPORT) THEN ASM_SMT_TAC[]; MP_TAC(ISPECL
    [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
    `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`; `dR:num->R`; `eC:C->num`; `dC:num->C`;
    `x:(num->bool)->bool`; `m:num->num`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_PREIMAGE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:R->num` STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check
    ((=) `m:num->num` o lhs o concl)) THEN MP_TAC(ISPECL
    [`A:diagonal_soup`; `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`;
    `dR:num->R`; `eC:C->num`; `dC:num->C`; `eK:K->num`; `dK:num->K`; `n:R->num`]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_SPARSITY_TRANSPORT) THEN ASM_SMT_TAC[];
      FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_SUPP) THEN MP_TAC(ISPECL
    [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
    `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`; `dR:num->R`; `eC:C->num`; `dC:num->C`;
    `x:(num->bool)->bool`; `m:R->num`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_TRANSPORT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`A:diagonal_soup`; `B:(num,num,num)tr_tensor_diagonal_soup`;
    `eR:R->num`; `dR:num->R`; `eK:K->num`; `dK:num->K`; `m:R->num`; `k:K`]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_TRANSPORT) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
      TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_SUPP) THEN STRIP_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_mcard (tr_tensor_diagonal_soup_group
    (A:diagonal_soup) m k) = tr_tensor_diagonal_mcard
    (tr_tensor_diagonal_soup_group (B:(num,num,num)tr_tensor_diagonal_soup) (tr_tensor_diagonal_mmap
    eR m) (eK k))` SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MCARD_MMAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN USE_THEN "hyp"
    MATCH_MP_TAC THEN EXISTS_TAC `x:(num->bool)->bool` THEN ASM_REWRITE_TAC[] THEN USE_THEN "kA"
    (fun th -> MESON_TAC[th; ASSUME `k IN tr_tensor_diagonal_soup_Key
    (A:diagonal_soup)`]); MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
    `A:diagonal_soup`; `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`;
    `dR:num->R`; `eC:C->num`; `dC:num->C`; `x:(num->bool)->bool`; `m:num->num`]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_VALID_PREIMAGE) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_THEN(X_CHOOSE_THEN `n:R->num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `m:num->num` o lhs o concl)) THEN SUBGOAL_THEN
    `(k:num) = (eK:K->num) ((dK:num->K) k) /\ dK k IN tr_tensor_diagonal_soup_Key
    (A:diagonal_soup)` STRIP_ASSUME_TAC THENL [USE_THEN "kB" (fun th ->
    MESON_TAC[th; ASSUME `k IN tr_tensor_diagonal_soup_Key
    (B:(num,num,num)tr_tensor_diagonal_soup)`]); ALL_TAC] THEN FIRST_X_ASSUM((fun th ->
    ONCE_REWRITE_TAC[th]) o check ((=) `k:num` o lhs o concl)) THEN MP_TAC(ISPECL
    [`A:diagonal_soup`; `B:(num,num,num)tr_tensor_diagonal_soup`; `eR:R->num`;
    `dR:num->R`; `eK:K->num`; `dK:num->K`; `n:R->num`; `(dK:num->K) k`]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_TRANSPORT) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_GROUP_SUPP;
      TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MCARD_MMAP]]); (REWRITE_TAC[tr_tensor_diagonal_soup_small_b]
    THEN ASM_REWRITE_TAC[]); (REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL [MP_TAC(ISPECL
    [`s:tr_tensor_diagonal_scale`; `B:(num,num,num)tr_tensor_diagonal_soup`;
    `A:diagonal_soup`; `dR:num->R`; `eR:R->num`; `dC:num->C`; `eC:C->num`;
    `dK:num->K`; `eK:K->num`; `w:num`; `k:num`] TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_TRANSPORT)
    THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_TRANSPORT THEN
    ASM_SMT_TAC[]])]);;

(* ------------------------------------------------------------------------- *)
(* Fast looms.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_loom_fast = new_definition
 `tr_tensor_diagonal_loom_fast s (L:(D,R)tr_tensor_diagonal_loom) (rowc:(R->bool)#(B->bool)#(R->B->bool)) <=>
    CARD (tr_tensor_diagonal_loom_D L) <= tr_tensor_diagonal_scale_B s 1 /\
    tr_tensor_diagonal_codec rowc /\ tr_tensor_diagonal_codec_dom rowc = tr_tensor_diagonal_loom_R L /\
    tr_tensor_diagonal_codec_fast rowc (tr_tensor_diagonal_scale_meso_width s)
        (tr_tensor_diagonal_scale_loom_budget s) /\
    tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s)
      (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env rowc))
      (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env rowc))
      (tr_tensor_diagonal_scale_loom_budget s) (tr_tensor_diagonal_loom_test L) /\
    tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_loom_R L)
      (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_scale_loom_budget s)
          (tr_tensor_diagonal_loom_mark L) /\
    tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_soup_input_codec s) (tr_tensor_diagonal_scale_meso_width
        s)
      (tr_tensor_diagonal_loom_R L) (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_scale_loom_budget
          s)
      (tr_tensor_diagonal_loom_label L) /\
    tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_loom_R L)
      (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_scale_loom_budget s)
          (tr_tensor_diagonal_loom_weight L) /\
    tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_loom_R L)
      (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_scale_loom_budget s)
          (tr_tensor_diagonal_loom_exp L) /\
    (!r. r IN tr_tensor_diagonal_loom_R L
         ==> abs (tr_tensor_diagonal_loom_exp L r) <= &2 pow tr_tensor_diagonal_scale_loom_budget s) /\
    (!d. d IN tr_tensor_diagonal_loom_D L
         ==> tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_loom_R L)
               (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_scale_loom_budget s)
               (\r. tr_tensor_diagonal_loom_charge L r d)) /\
    (!r d. r IN tr_tensor_diagonal_loom_R L /\ d IN tr_tensor_diagonal_loom_D L
           ==> abs (tr_tensor_diagonal_loom_charge L r d) <= &2 pow tr_tensor_diagonal_scale_loom_budget s)`;;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_INJ_NUM = prove
 (`!X:A->bool. FINITE X ==> ?e:A->num. !x y. x IN X /\ y IN X /\ e x = e y ==> x = y`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG; BIJ; INJ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_REBIT = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (e:B->num) w (U:X->bool) S k q.
     tr_tensor_diagonal_codec c /\
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> (tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_rebit c e) w U S k q <=>
          tr_tensor_diagonal_codec_emits c w U S k q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_REBIT) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_REBIT_SEL = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> !i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\
               (@e:B->num. !i j. i IN tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j
                   IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j) i = (@e:B->num. !i j. i IN
                   tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
                   tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j) j ==> i = j`,
  GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_SPEED_INJ_NUM THEN ASM_MESON_TAC[tr_tensor_diagonal_codec]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_REBIT_FACTS = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_rebit c (@e:B->num. !i j. i IN
         tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
         tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_rebit c (@e:B->num. !i j. i IN
             tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
             tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)) = tr_tensor_diagonal_codec_dom c /\
         tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_rebit c (@e:B->num. !i j. i IN
             tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
             tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)) = tr_tensor_diagonal_codec_src c /\
         (!w k. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_rebit c (@e:B->num. !i j. i IN
             tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
             tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)) w k <=>
                tr_tensor_diagonal_codec_fast c w k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_REBIT_SEL) THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `(@e:B->num. !i j. i IN tr_tensor_diagonal_codec_idx
      (c:diagonal_codec) /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)`]
      TR_TENSOR_DIAGONAL_CODEC_REBIT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EASY_REBIT = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x.
     tr_tensor_diagonal_codec c
     ==> (tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_rebit c (@e:B->num. !i j. i IN
         tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
         tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)) w U S k x <=>
          tr_tensor_diagonal_codec_easy c w U S k x)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_REBIT_SEL; TR_TENSOR_DIAGONAL_CODEC_REBIT]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_REBIT_SEL = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k q.
     tr_tensor_diagonal_codec c
     ==> (tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_rebit c (@e:B->num. !i j. i IN
         tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ j IN
         tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)) w U S k q <=>
          tr_tensor_diagonal_codec_emits c w U S k q)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_REBIT_SEL;
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_REBIT]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_OF_DATA = prove
 (`!s (A:diagonal_soup) w k
    (rowc:(R->bool)#(B1->bool)#(R->B1->bool)) (key:(K->bool)#(B2->bool)#(K->B2->bool))
    (coord:(C->bool)#(B3->bool)#(C->B3->bool)).
     tr_tensor_diagonal_soup_fast_data s A w k rowc key coord
     ==> tr_tensor_diagonal_soup_fast s A w k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_soup_fast_data]) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_fast] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_diagonal_codec_rebit (rowc:(R->bool)#(B1->bool)#(R->B1->bool))
       (@e:B1->num. !i j. i IN tr_tensor_diagonal_codec_idx rowc /\ j IN tr_tensor_diagonal_codec_idx rowc /\
                          e i = e j ==> i = j)`;
    `tr_tensor_diagonal_codec_rebit (key:(K->bool)#(B2->bool)#(K->B2->bool))
       (@e:B2->num. !i j. i IN tr_tensor_diagonal_codec_idx key /\ j IN tr_tensor_diagonal_codec_idx key /\
                          e i = e j ==> i = j)`;
    `tr_tensor_diagonal_codec_rebit (coord:(C->bool)#(B3->bool)#(C->B3->bool))
       (@e:B3->num. !i j. i IN tr_tensor_diagonal_codec_idx coord /\ j IN tr_tensor_diagonal_codec_idx coord
           /\
                          e i = e j ==> i = j)`] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_soup_fast_data; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_REBIT_FACTS;
               TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EASY_REBIT;
                   TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_REBIT_SEL]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_LEN = prove
 (`!(c:diagonal_codec) w k.
     tr_tensor_diagonal_codec_fast c w k ==> tr_tensor_diagonal_codec_len c <= k`,
  SIMP_TAC[tr_tensor_diagonal_codec_fast]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_DIGITS_OF_BIT = prove
 (`!w (U:A->bool) S k b (v:bool->int).
     tr_tensor_diagonal_bit w U S k b ==> tr_tensor_diagonal_digits w U S (k + 1) (\s. v (b s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `i:num` THEN
  FIRST_ASSUM(MP_TAC o SPEC `\t:bool. tr_tensor_diagonal_int_testbit ((v:bool->int) t) i` o
    MATCH_MP TR_TENSOR_DIAGONAL_BIT_MAP) THEN
  REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CLOG2_LE = prove
 (`!n. tr_tensor_diagonal_clog2 n <= n`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_CLOG2; LT_POW2_REFL]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CUT_FAST_DATA = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (rowc:(R->bool)#(B->bool)#(R->B->bool))
     (P:(R,num)tr_tensor_diagonal_loom_cut_params).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_fast s L rowc /\
     tr_tensor_diagonal_loom_cut_params s L P /\
     (!r. tr_tensor_diagonal_loom_cut_params_name P r =
          tr_tensor_diagonal_codec_embed_fin rowc (tr_tensor_diagonal_scale_meso_names s) r) /\
     (!r d. r IN tr_tensor_diagonal_loom_R L /\ ~(d IN tr_tensor_diagonal_loom_D L)
            ==> tr_tensor_diagonal_loom_charge L r d = &0)
     ==> tr_tensor_diagonal_soup_fast_data s (tr_tensor_diagonal_loom_cut_params_soup s L P)
           (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_scale_B s (10 EXP 200))
           (tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_codec_prod
               (rowc:(R->bool)#(B->bool)#(R->B->bool)) (tr_tensor_diagonal_meso_scheme_codec
               (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params)))))
               (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P))
               (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
               (tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool
               (tr_tensor_diagonal_soup_input_codec s)) (tr_tensor_diagonal_codec_sum
               (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_loom_D L)) (tr_tensor_diagonal_codec_prod
               (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod
               (rowc:(R->bool)#(B->bool)#(R->B->bool)) (tr_tensor_diagonal_meso_scheme_codec
               (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params))))
               tr_tensor_diagonal_codec_port) (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod
               (rowc:(R->bool)#(B->bool)#(R->B->bool)) (tr_tensor_diagonal_meso_scheme_codec
               (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params))))
               tr_tensor_diagonal_codec_port))))`,
  (REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "scale") (CONJUNCTS_THEN2 (LABEL_TAC
    "loom") (CONJUNCTS_THEN2 (LABEL_TAC "lfast") (CONJUNCTS_THEN2 (LABEL_TAC "cut") (CONJUNCTS_THEN2
    (LABEL_TAC "name") (LABEL_TAC "chD"))))))) THEN
  (USE_THEN "lfast" ((CONJUNCTS_THEN2 (LABEL_TAC "dim") (CONJUNCTS_THEN2 (LABEL_TAC "rowv")
    (CONJUNCTS_THEN2 (LABEL_TAC "rowd") (CONJUNCTS_THEN2 (LABEL_TAC "rowf") (CONJUNCTS_THEN2
    (LABEL_TAC "test") (CONJUNCTS_THEN2 (LABEL_TAC "mark") (CONJUNCTS_THEN2 (LABEL_TAC "label")
    (CONJUNCTS_THEN2 (LABEL_TAC "wt") (CONJUNCTS_THEN2 (LABEL_TAC "ex") (CONJUNCTS_THEN2 (LABEL_TAC
    "exb") (CONJUNCTS_THEN2 (LABEL_TAC "chg") (LABEL_TAC "chb")))))))))))) o
    REWRITE_RULE[tr_tensor_diagonal_loom_fast; tr_tensor_diagonal_scale_meso_width;
    tr_tensor_diagonal_scale_loom_budget])) THEN
  (USE_THEN "cut" ((CONJUNCTS_THEN2 (LABEL_TAC "sch") (CONJUNCTS_THEN2 (LABEL_TAC "sepv")
    (CONJUNCTS_THEN2 (LABEL_TAC "sepd") (CONJUNCTS_THEN2 (LABEL_TAC "sepf") (CONJUNCTS_THEN2
    (LABEL_TAC "sepk") (CONJUNCTS_THEN2 (LABEL_TAC "sept") (CONJUNCTS_THEN2 (LABEL_TAC "nmb")
    (LABEL_TAC "nmi")))))))) o REWRITE_RULE[GSYM CONJ_ASSOC] o
    REWRITE_RULE[tr_tensor_diagonal_loom_cut_params; tr_tensor_diagonal_meso_scheme;
    tr_tensor_diagonal_scale_meso_width; tr_tensor_diagonal_scale_meso_budget])) THEN
  (USE_THEN "loom" ((CONJUNCTS_THEN2 (LABEL_TAC "finR") (CONJUNCTS_THEN2 (LABEL_TAC "finD")
    (CONJUNCTS_THEN2 (LABEL_TAC "lpid") (LABEL_TAC "wb")))) o
    REWRITE_RULE[tr_tensor_diagonal_loom])) THEN
  (REWRITE_TAC[tr_tensor_diagonal_soup_fast_data; tr_tensor_diagonal_loom_cut_params_soup;
    tr_tensor_diagonal_soup_Row; tr_tensor_diagonal_soup_Coord; tr_tensor_diagonal_soup_Key;
    tr_tensor_diagonal_soup_charge; tr_tensor_diagonal_soup_ext_charge;
    tr_tensor_diagonal_soup_threshold; tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_weight;
    tr_tensor_diagonal_soup_key]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod
    (rowc:(R->bool)#(B->bool)#(R->B->bool)) (tr_tensor_diagonal_meso_scheme_codec
    (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params))))`
    (LABEL_TAC "colv") THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod
    (rowc:(R->bool)#(B->bool)#(R->B->bool)) (tr_tensor_diagonal_meso_scheme_codec
    (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params)))) =
    tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom) CROSS
    tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_loom_cut_params_sep P))` (LABEL_TAC "cold") THENL
    [REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS] THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (ABBREV_TAC `colc = tr_tensor_diagonal_codec_prod (rowc:(R->bool)#(B->bool)#(R->B->bool))
    (tr_tensor_diagonal_meso_scheme_codec (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params)))`) THEN
  (USE_THEN "cold" (fun cd -> USE_THEN "colv" (CONJUNCTS_THEN2 (LABEL_TAC "envv") (LABEL_TAC "envd"
    o REWRITE_RULE[cd]) o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENV))) THEN
  (USE_THEN "envv" (LABEL_TAC "rowCv" o SPEC `tr_tensor_diagonal_loom_cut_params_good
    (L:(D,R)tr_tensor_diagonal_loom) (P:(R,num)tr_tensor_diagonal_loom_cut_params)` o MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_SUBTYPE)) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_subtype
    (tr_tensor_diagonal_codec_env (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P)) =
    tr_tensor_diagonal_loom_cut_params_row L (P:(R,num)tr_tensor_diagonal_loom_cut_params)`
    (LABEL_TAC "rowCd") THENL [REWRITE_TAC[tr_tensor_diagonal_codec_subtype;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_row; tr_tensor_diagonal_loom_cut_params_color;
    tr_tensor_diagonal_loom_cut_params_alphabet]; ALL_TAC]) THEN
  (USE_THEN "rowCd" (fun th -> LABEL_TAC "id" (REWRITE_RULE[th] (ISPECL
    [`tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P)`;
    `tr_tensor_diagonal_scale_B s 1000`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID)))) THEN
  (USE_THEN "id" (LABEL_TAC "self" o REWRITE_RULE[] o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EASY_SELF o
    REWRITE_RULE[TR_TENSOR_DIAGONAL_CODEC_EASY_SUBTYPE_IFF])) THEN
  (USE_THEN "id" (fun th -> LABEL_TAC "nbr" (GEN `i:num` (DISCH `i < 4` (REWRITE_RULE[] (MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EASY_NBR (CONJ (REWRITE_RULE[TR_TENSOR_DIAGONAL_CODEC_EASY_SUBTYPE_IFF]
    th) (ASSUME `i < 4`)))))))) THEN
  (SUBGOAL_THEN `(tr_tensor_diagonal_codec_easy (rowc:(R->bool)#(B->bool)#(R->B->bool))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_loom_cut_params_row
    (L:(D,R)tr_tensor_diagonal_loom) (P:(R,num)tr_tensor_diagonal_loom_cut_params))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good L P))) 0 (\x. FST (FST x))) /\
    (tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_meso_scheme_codec
    (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params)))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_loom_cut_params_row
    (L:(D,R)tr_tensor_diagonal_loom) P) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good L P))) 0 (\x. SND (FST x)))` (CONJUNCTS_THEN2
    (LABEL_TAC "base") (LABEL_TAC "lab")) THENL [USE_THEN "self" MP_TAC THEN EXPAND_TAC "colc" THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!r. r IN tr_tensor_diagonal_loom_cut_params_row (L:(D,R)tr_tensor_diagonal_loom)
    (P:(R,num)tr_tensor_diagonal_loom_cut_params) ==> FST (FST r) IN tr_tensor_diagonal_loom_R L /\
    SND (FST r) IN tr_tensor_diagonal_sep_scheme_alphabet
    (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep P)) /\
    (!i. i < 4 ==> FST (FST (SND r i)) IN tr_tensor_diagonal_loom_R L /\ SND (FST (SND r i)) IN
    tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_loom_cut_params_sep P)) /\ SND (SND r i) < 4)` (LABEL_TAC "mem") THENL
    [X_GEN_TAC `r:(R#num)#(num->(R#num)#num)` THEN
    REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_row; IN_ELIM_THM;
    tr_tensor_diagonal_loom_cut_params_color; tr_tensor_diagonal_loom_cut_params_alphabet;
    tr_tensor_diagonal_env; tr_tensor_diagonal_dart; tr_tensor_diagonal_port; IN_CROSS_FST_SND;
    IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "i")) THEN ASM_REWRITE_TAC[IN_CROSS_FST_SND] THEN
    SIMP_TAC[]; ALL_TAC]) THEN
  (LABEL_TAC "id0" (ISPECL [`tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool))`; `tr_tensor_diagonal_scale_B s 1000`;
    `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID)) THEN
  (USE_THEN "id0" (LABEL_TAC "self0" o REWRITE_RULE[] o MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EASY_SELF)) THEN
  (USE_THEN "id0" (fun th -> LABEL_TAC "nbr0" (GEN `i:num` (DISCH `i < 4` (REWRITE_RULE[] (MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EASY_NBR (CONJ th (ASSUME `i < 4`)))))))) THEN
  (SUBGOAL_THEN `(tr_tensor_diagonal_codec_easy (rowc:(R->bool)#(B->bool)#(R->B->bool))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) 0 (\x. FST (FST x))) /\ (tr_tensor_diagonal_codec_easy
    (tr_tensor_diagonal_meso_scheme_codec (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params))) (tr_tensor_diagonal_scale_B s 1000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) 0 (\x. SND (FST x)))` (CONJUNCTS_THEN2 (LABEL_TAC "base0")
    (LABEL_TAC "lab0")) THENL [USE_THEN "self0" MP_TAC THEN EXPAND_TAC "colc" THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!i. i < 4 ==> tr_tensor_diagonal_codec_easy (rowc:(R->bool)#(B->bool)#(R->B->bool))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) 0 (\x. FST (FST (SND x i))) /\
    tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_meso_scheme_codec
    (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params)))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    colc)) (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env colc)) 0 (\x. SND (FST (SND x
    i))) /\ tr_tensor_diagonal_codec_easy tr_tensor_diagonal_codec_port (tr_tensor_diagonal_scale_B
    s 1000) (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env colc))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env colc)) 0 (\x. SND (SND x i))`
    (LABEL_TAC "nb0") THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "nbr0" (MP_TAC o C MP
    (ASSUME `i < 4`) o SPEC `i:num`) THEN EXPAND_TAC "colc" THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!e. e IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool))) ==> FST (FST e) IN
    tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom) /\ SND (FST e) IN
    tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params))) /\ (!i.
    i < 4 ==> FST (FST (SND e i)) IN tr_tensor_diagonal_loom_R L /\ SND (FST (SND e i)) IN
    tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_loom_cut_params_sep P)) /\ SND (SND e i) < 4)` (LABEL_TAC "mem0") THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:(R#num)#(num->(R#num)#num)` THEN
    REWRITE_TAC[tr_tensor_diagonal_env; tr_tensor_diagonal_dart; tr_tensor_diagonal_port;
    IN_CROSS_FST_SND; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "i")) THEN
    ASM_REWRITE_TAC[IN_CROSS_FST_SND] THEN SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 1000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) (tr_tensor_diagonal_scale_B s (10 EXP 20)) (\e.
    tr_tensor_diagonal_loom_test (L:(D,R)tr_tensor_diagonal_loom) (tr_tensor_diagonal_env_map FST
    e))` (LABEL_TAC "testbit") THENL [MP_TAC(ISPECL [`tr_tensor_diagonal_codec_env
    (rowc:(R->bool)#(B->bool)#(R->B->bool))`; `tr_tensor_diagonal_scale_B s 1000`;
    `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))`;
    `tr_tensor_diagonal_scale_B s (10 EXP 20)`; `0`; `tr_tensor_diagonal_loom_test
    (L:(D,R)tr_tensor_diagonal_loom)`; `tr_tensor_diagonal_env_map (FST:R#num->R)`]
    TR_TENSOR_DIAGONAL_BIT_COMP) THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_THEN
    MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [USE_THEN "rowv" (fun th -> REWRITE_TAC[MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_ENV th]); USE_THEN "test" ACCEPT_TAC;
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ENV_IFF] THEN CONJ_TAC THENL
    [REWRITE_TAC[tr_tensor_diagonal_env_map] THEN USE_THEN "base0" ACCEPT_TAC; X_GEN_TAC `i:num`
    THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC
    `\x:(R#num)#(num->(R#num)#num). (FST (FST (SND x i)), SND (SND x i))` THEN CONJ_TAC THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN USE_THEN "nb0" (fun th -> MP_TAC(C MP
    (ASSUME `i < 4`) (SPEC `i:num` th))) THEN SIMP_TAC[];
    ASM_REWRITE_TAC[tr_tensor_diagonal_env_map; RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM;
    tr_tensor_diagonal_on_dart]]]; X_GEN_TAC `e:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_MESO_ENV_DOM] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_MESO_ENV_MAP_IN THEN EXISTS_TAC `tr_tensor_diagonal_loom_R
    (L:(D,R)tr_tensor_diagonal_loom) CROSS tr_tensor_diagonal_sep_scheme_alphabet
    (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params)))` THEN CONJ_TAC THENL
    [REWRITE_TAC[IN_CROSS_FST_SND] THEN SIMP_TAC[]; UNDISCH_TAC `e IN tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_codec_env (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))` THEN
    ASM_REWRITE_TAC[]]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `2 EXP tr_tensor_diagonal_codec_len (rowc:(R->bool)#(B->bool)#(R->B->bool)) <=
    tr_tensor_diagonal_scale_meso_names s` (LABEL_TAC "namelt") THENL
    [REWRITE_TAC[tr_tensor_diagonal_scale_meso_names; LE_EXP; ARITH_EQ] THEN USE_THEN "rowf" (fun th
    -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_LEN th]); ALL_TAC]) THEN
  (SUBGOAL_THEN `!x. tr_tensor_diagonal_codec_easy (rowc:(R->bool)#(B->bool)#(R->B->bool))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) 0 x ==> tr_tensor_diagonal_codec_easy
    (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    colc)) (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env colc)) 0 (\e.
    tr_tensor_diagonal_loom_cut_params_name (P:(R,num)tr_tensor_diagonal_loom_cut_params) (x e))`
    (LABEL_TAC "nameE") THENL [GEN_TAC THEN DISCH_TAC THEN USE_THEN "name" (fun th ->
    REWRITE_TAC[th]) THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EMBED_FIN THEN
    ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 1000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) (tr_tensor_diagonal_scale_B s (10 EXP 100)) (\e.
    tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_loom_cut_params_sep P)) (tr_tensor_diagonal_env_map (\a.
    tr_tensor_diagonal_loom_cut_params_name P (FST a),SND a) e))` (LABEL_TAC "sepbit") THENL
    [MP_TAC(ISPECL [`tr_tensor_diagonal_codec_env (tr_tensor_diagonal_codec_prod
    (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
    (tr_tensor_diagonal_meso_scheme_codec (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params))))`; `tr_tensor_diagonal_scale_B s 1000`;
    `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))`;
    `tr_tensor_diagonal_scale_B s (10 EXP 100)`; `0`; `tr_tensor_diagonal_sep_scheme_test
    (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params)))`; `tr_tensor_diagonal_env_map (\a:R#num.
    tr_tensor_diagonal_loom_cut_params_name (P:(R,num)tr_tensor_diagonal_loom_cut_params) (FST
    a),SND a)`] TR_TENSOR_DIAGONAL_BIT_COMP) THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC(CONJUNCT1(UNDISCH(SPEC_ALL
    TR_TENSOR_DIAGONAL_CODEC_ENV)) |> DISCH_ALL) THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD
    THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_FIN]; USE_THEN "sept" ACCEPT_TAC;
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ENV_IFF] THEN CONJ_TAC THENL
    [REWRITE_TAC[tr_tensor_diagonal_env_map] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD
    THEN CONJ_TAC THENL [USE_THEN "nameE" (MP_TAC o SPEC `\x:(R#num)#(num->(R#num)#num). FST (FST
    x)`) THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN USE_THEN "base0" ACCEPT_TAC; USE_THEN
    "lab0" ACCEPT_TAC]; X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC `\x:(R#num)#(num->(R#num)#num).
    ((tr_tensor_diagonal_loom_cut_params_name (P:(R,num)tr_tensor_diagonal_loom_cut_params) (FST
    (FST (SND x i))), SND (FST (SND x i))), SND (SND x i))` THEN CONJ_TAC THENL [USE_THEN "nb0" (fun
    th -> STRIP_ASSUME_TAC(C MP (ASSUME `i < 4`) (SPEC `i:num` th))) THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN CONJ_TAC THENL [USE_THEN "nameE" (MP_TAC o SPEC
    `\x:(R#num)#(num->(R#num)#num). FST (FST (SND x i))`) THEN REWRITE_TAC[] THEN DISCH_THEN
    MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]; FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[tr_tensor_diagonal_env_map; RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM;
    tr_tensor_diagonal_on_dart]]]; X_GEN_TAC `e:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_MESO_ENV_DOM] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS] THEN USE_THEN "sepd" (fun th ->
    REWRITE_TAC[th]) THEN REWRITE_TAC[tr_tensor_diagonal_codec_fin;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MESO_ENV_MAP_IN THEN
    EXISTS_TAC `tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom) CROSS
    tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_meso_scheme_to_sep_scheme
    (tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params)))` THEN
    CONJ_TAC THENL [REWRITE_TAC[IN_CROSS_FST_SND; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; UNDISCH_TAC `e
    IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))` THEN ASM_REWRITE_TAC[]]]; ALL_TAC])
    THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 1000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_env colc)) (tr_tensor_diagonal_scale_B s (10 EXP 20) +
    tr_tensor_diagonal_scale_B s (10 EXP 100) + 1) (tr_tensor_diagonal_loom_cut_params_good
    (L:(D,R)tr_tensor_diagonal_loom) P)` (LABEL_TAC "goodbit") THENL [USE_THEN "testbit" (fun t1 ->
    USE_THEN "sepbit" (fun t2 -> MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    TR_TENSOR_DIAGONAL_BIT_CONGR) (REWRITE_RULE[] (MATCH_MP TR_TENSOR_DIAGONAL_BIT_AND (CONJ t1
    t2)))))) THEN REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_good]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool))) (tr_tensor_diagonal_scale_B s 1000) (5
    * (tr_tensor_diagonal_scale_B s (10 EXP 20) + tr_tensor_diagonal_scale_B s (10 EXP 100) + 1) +
    24)` (LABEL_TAC "envfast") THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_ENV THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "colc" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD
    THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_subtype
    (tr_tensor_diagonal_codec_env (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_scale_B s (10 EXP 200))` (LABEL_TAC
    "rowCfast") THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN EXISTS_TAC `(5 *
    (tr_tensor_diagonal_scale_B s (10 EXP 20) + tr_tensor_diagonal_scale_B s (10 EXP 100) + 1) + 24)
    + (tr_tensor_diagonal_scale_B s (10 EXP 20) + tr_tensor_diagonal_scale_B s (10 EXP 100) + 1) +
    1` THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_SUBTYPE THEN
    ASM_REWRITE_TAC[]; USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] [])]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_soup_input_codec s)` (LABEL_TAC
    "inpv") THENL [REWRITE_TAC[tr_tensor_diagonal_soup_input_codec] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_PROD THEN SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_WORD;
    TR_TENSOR_DIAGONAL_CODEC_BOOL; FINITE_NUMSEG_LT]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s) =
    tr_tensor_diagonal_scale_pid s CROSS (:bool)` (LABEL_TAC "inpd") THENL
    [REWRITE_TAC[tr_tensor_diagonal_soup_input_codec; TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS;
    tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_bool;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; tr_tensor_diagonal_scale_pid]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod
    tr_tensor_diagonal_codec_bool (tr_tensor_diagonal_soup_input_codec s))` (LABEL_TAC "recv") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_BOOL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod
    tr_tensor_diagonal_codec_bool (tr_tensor_diagonal_soup_input_codec s)) =
    tr_tensor_diagonal_loom_receipt s` (LABEL_TAC "recd") THENL
    [REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
    tr_tensor_diagonal_loom_receipt]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)) tr_tensor_diagonal_codec_port)`
    (LABEL_TAC "dartv") THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_PORT]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)) tr_tensor_diagonal_codec_port) =
    tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color
    (L:(D,R)tr_tensor_diagonal_loom) P)` (LABEL_TAC "dartd") THENL [EXPAND_TAC "colc" THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS; TR_TENSOR_DIAGONAL_CODEC_PORT] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tr_tensor_diagonal_dart;
    tr_tensor_diagonal_loom_cut_params_color; tr_tensor_diagonal_loom_cut_params_alphabet];
    ALL_TAC]) THEN
  (USE_THEN "finD" (LABEL_TAC "tinyv" o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_TINY)) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom))) = tr_tensor_diagonal_loom_D L`
    (LABEL_TAC "tinyd") THENL [REWRITE_TAC[tr_tensor_diagonal_codec_tiny;
    tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_sum
    (tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool
    (tr_tensor_diagonal_soup_input_codec s)) (tr_tensor_diagonal_codec_sum
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)))
    (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)) tr_tensor_diagonal_codec_port)
    (tr_tensor_diagonal_codec_prod colc tr_tensor_diagonal_codec_port))))` (LABEL_TAC "coordv")
    THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_SUM THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_SUM THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_sum
    (tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool
    (tr_tensor_diagonal_soup_input_codec s)) (tr_tensor_diagonal_codec_sum
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)))
    (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)) tr_tensor_diagonal_codec_port)
    (tr_tensor_diagonal_codec_prod colc tr_tensor_diagonal_codec_port)))) = IMAGE INL
    (tr_tensor_diagonal_loom_receipt s) UNION IMAGE INR (IMAGE INL (tr_tensor_diagonal_loom_D L)
    UNION IMAGE INR (tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L
    (P:(R,num)tr_tensor_diagonal_loom_cut_params)) CROSS tr_tensor_diagonal_dart
    (tr_tensor_diagonal_loom_cut_params_color L P)))` (LABEL_TAC "coordd") THENL [EXPAND_TAC "colc"
    THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS; TR_TENSOR_DIAGONAL_CODEC_PORT] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tr_tensor_diagonal_dart;
    tr_tensor_diagonal_loom_cut_params_color; tr_tensor_diagonal_loom_cut_params_alphabet];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_fin
    (tr_tensor_diagonal_scale_meso_names s)) (tr_tensor_diagonal_scale_B s 1000)
    (tr_tensor_diagonal_scale_B s (10 EXP 200))` (LABEL_TAC "keyfast") THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN EXISTS_TAC `(tr_tensor_diagonal_clog2
    (tr_tensor_diagonal_scale_meso_names s) + 3) * 3` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_FIN] THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_meso_names; TR_TENSOR_DIAGONAL_DSL_ARITH_CLOG2_EXP] THEN
    USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] []); ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_prod
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)) tr_tensor_diagonal_codec_port)
    (tr_tensor_diagonal_scale_B s 1000) ((tr_tensor_diagonal_scale_B s (10 EXP 20) +
    tr_tensor_diagonal_scale_B s (10 EXP 100) + 1) + 3 + 1)` (LABEL_TAC "dartfast") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_PORT;
    TR_TENSOR_DIAGONAL_CODEC_FAST_PORT] THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "colc" THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_sum
    (tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool
    (tr_tensor_diagonal_soup_input_codec s)) (tr_tensor_diagonal_codec_sum
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)))
    (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)) tr_tensor_diagonal_codec_port)
    (tr_tensor_diagonal_codec_prod colc tr_tensor_diagonal_codec_port))))
    (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_scale_B s (10 EXP 200))` (LABEL_TAC
    "coordfast") THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN EXISTS_TAC `3 * ((1 +
    (CARD {i:num | i < tr_tensor_diagonal_scale_L s} + 1 + 1) + 1) + (3 * ((tr_tensor_diagonal_clog2
    (CARD (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom))) + 3) * 3 +
    (((tr_tensor_diagonal_scale_B s (10 EXP 20) + tr_tensor_diagonal_scale_B s (10 EXP 100) + 1) + 3
    + 1) + ((tr_tensor_diagonal_scale_B s (10 EXP 20) + tr_tensor_diagonal_scale_B s (10 EXP 100) +
    1) + 3 + 1) + 1)) + 5)) + 5` THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_SUM
    THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_SUM
    THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_CODEC_FAST_BOOL] THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_input_codec] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_WORD;
    TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_CODEC_FAST_WORD;
    TR_TENSOR_DIAGONAL_CODEC_FAST_BOOL; FINITE_NUMSEG_LT]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_SUM THEN ASM_REWRITE_TAC[] THEN USE_THEN "finD" (fun th ->
    REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_CODEC_FAST_TINY th]) THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_PROD THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN ASM_REWRITE_TAC[]]]; REWRITE_TAC[CARD_NUMSEG_LT] THEN
    MP_TAC(SPEC `CARD (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom))`
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CLOG2_LE) THEN USE_THEN "dim" (fun d -> DISCH_THEN(fun c ->
    USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [c; d] [])))]; ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL [(USE_THEN "rowCv" ACCEPT_TAC); (USE_THEN "rowCd" ACCEPT_TAC);
    (REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_FIN]); (REWRITE_TAC[tr_tensor_diagonal_codec_fin;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]); (USE_THEN "coordv" ACCEPT_TAC); (USE_THEN "coordd"
    ACCEPT_TAC); (USE_THEN "rowCfast" ACCEPT_TAC); (USE_THEN "keyfast" ACCEPT_TAC); (USE_THEN
    "coordfast" ACCEPT_TAC); (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC
    `\r:(R#num)#(num->(R#num)#num). tr_tensor_diagonal_sep_scheme_key
    (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params))) (SND (FST r))` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_meso_scheme_codec (tr_tensor_diagonal_loom_cut_params_sep
    (P:(R,num)tr_tensor_diagonal_loom_cut_params))) * 0 + tr_tensor_diagonal_scale_B s (10 EXP 100)`
    THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_COMP THEN REPEAT CONJ_TAC THENL
    [USE_THEN "sepv" ACCEPT_TAC; USE_THEN "sepk" ACCEPT_TAC; USE_THEN "lab" ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN USE_THEN
    "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[]]; REWRITE_TAC[MULT_CLAUSES;
    ADD_CLAUSES] THEN USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] [])];
    REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_key]]);
    (REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST]);
    (REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_base] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_codec_len
    (rowc:(R->bool)#(B->bool)#(R->B->bool)) * 0 + tr_tensor_diagonal_scale_B s (10 EXP 20)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_COMP THEN REPEAT CONJ_TAC THENL [USE_THEN
    "rowv" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN USE_THEN "wt" ACCEPT_TAC; USE_THEN "base" ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN USE_THEN
    "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[]]; REWRITE_TAC[MULT_CLAUSES;
    ADD_CLAUSES] THEN USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] [])]);
    (REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_base] THEN X_GEN_TAC
    `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN TRANS_TAC INT_LE_TRANS `(&2:int) pow
    tr_tensor_diagonal_scale_B s (10 EXP 20)` THEN CONJ_TAC THENL [USE_THEN "exb" MATCH_MP_TAC THEN
    USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[]; MATCH_MP_TAC
    INT_POW_MONO THEN CONJ_TAC THENL [INT_ARITH_TAC; USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [] [])]]); (REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_base] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_codec_len
    (rowc:(R->bool)#(B->bool)#(R->B->bool)) * 0 + tr_tensor_diagonal_scale_B s (10 EXP 20)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_COMP THEN REPEAT CONJ_TAC THENL [USE_THEN
    "rowv" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN USE_THEN "ex" ACCEPT_TAC; USE_THEN "base" ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN USE_THEN
    "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[]]; REWRITE_TAC[MULT_CLAUSES;
    ADD_CLAUSES] THEN USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] [])]);
    (REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_base] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO THEN EXISTS_TAC `((tr_tensor_diagonal_scale_B s (10 EXP 20)
    + 1) + (tr_tensor_diagonal_scale_B s (10 EXP 20) + 1)) + (tr_tensor_diagonal_scale_B s (10 EXP
    20) + 4 * (1 + 1))` THEN CONJ_TAC) THENL [(MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM
    THEN CONJ_TAC) THENL [(MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC
    `\(r:(R#num)#(num->(R#num)#num)) b. tr_tensor_diagonal_post_at (T, tr_tensor_diagonal_loom_label
    (L:(D,R)tr_tensor_diagonal_loom) (FST (FST r))) (if tr_tensor_diagonal_loom_mark L (FST (FST r))
    then &1 else &0) b + tr_tensor_diagonal_post_at (F, tr_tensor_diagonal_loom_label L (FST (FST
    r))) (--(if tr_tensor_diagonal_loom_mark L (FST (FST r)) then &1 else &0)) b` THEN CONJ_TAC
    THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC
    THENL (map (fun g -> MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE THEN REPEAT CONJ_TAC
    THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `tr_tensor_diagonal_codec_len
    (rowc:(R->bool)#(B->bool)#(R->B->bool)) * 0 + tr_tensor_diagonal_scale_B s (10 EXP 20)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_COMP THEN REPEAT CONJ_TAC THENL
    [USE_THEN "rowv" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN USE_THEN "label" ACCEPT_TAC; USE_THEN "base"
    ACCEPT_TAC; ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN
    USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[]];
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC]; X_GEN_TAC `r:(R#num)#(num->(R#num)#num)`
    THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[tr_tensor_diagonal_loom_receipt;
    IN_CROSS_FST_SND; IN_UNIV] THEN USE_THEN "lpid" MATCH_MP_TAC THEN USE_THEN "mem" (fun th ->
    FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[]; MP_TAC(ISPECL [`tr_tensor_diagonal_scale_B s
    1000`; `tr_tensor_diagonal_loom_cut_params_row (L:(D,R)tr_tensor_diagonal_loom)
    (P:(R,num)tr_tensor_diagonal_loom_cut_params)`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P))`;
    `tr_tensor_diagonal_scale_B s (10 EXP 20)`; `\x:(R#num)#(num->(R#num)#num).
    tr_tensor_diagonal_loom_mark (L:(D,R)tr_tensor_diagonal_loom) (FST (FST x))`; g]
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_DIGITS_OF_BIT) THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC
    THEN MP_TAC(ISPECL [`rowc:(R->bool)#(B->bool)#(R->B->bool)`; `tr_tensor_diagonal_scale_B s
    1000`; `tr_tensor_diagonal_loom_cut_params_row (L:(D,R)tr_tensor_diagonal_loom)
    (P:(R,num)tr_tensor_diagonal_loom_cut_params)`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P))`;
    `tr_tensor_diagonal_scale_B s (10 EXP 20)`; `0`; `tr_tensor_diagonal_loom_mark
    (L:(D,R)tr_tensor_diagonal_loom)`; `\x:(R#num)#(num->(R#num)#num). FST (FST x)`]
    TR_TENSOR_DIAGONAL_BIT_COMP) THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_THEN
    MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [USE_THEN "rowv" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN
    USE_THEN "mark" ACCEPT_TAC; USE_THEN "base" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN X_GEN_TAC
    `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC
    o MATCH_MP th)) THEN SIMP_TAC[]]; REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_ABS_0; INT_NEG_0] THEN SIMP_TAC[INT_POW_LE_1;
    INT_POW_LE; INT_POS; INT_ARITH `&1:int <= &2`]; ARITH_TAC]) [`\t. if t then &1 else &0:int`;
    `\t. --(if t then &1 else &0):int`]); REWRITE_TAC[tr_tensor_diagonal_loom_money;
    tr_tensor_diagonal_loom_ticket]]); (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM THEN
    CONJ_TAC) THENL [(MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [X_GEN_TAC `d:D` THEN DISCH_TAC THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_codec_len
    (rowc:(R->bool)#(B->bool)#(R->B->bool)) * 0 + tr_tensor_diagonal_scale_B s (10 EXP 20)` THEN
    CONJ_TAC THENL [MP_TAC(ISPECL [`rowc:(R->bool)#(B->bool)#(R->B->bool)`;
    `tr_tensor_diagonal_scale_B s 1000`; `tr_tensor_diagonal_loom_cut_params_row
    (L:(D,R)tr_tensor_diagonal_loom) (P:(R,num)tr_tensor_diagonal_loom_cut_params)`;
    `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_codec_env
    (colc:(R#num->bool)#(B+num->bool)#(R#num->B+num->bool)))
    (tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) P))`;
    `tr_tensor_diagonal_scale_B s (10 EXP 20)`; `0`; `\r. tr_tensor_diagonal_loom_charge
    (L:(D,R)tr_tensor_diagonal_loom) r d`; `\x:(R#num)#(num->(R#num)#num). FST (FST x)`]
    TR_TENSOR_DIAGONAL_DIGITS_COMP) THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT
    CONJ_TAC THENL [USE_THEN "rowv" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN USE_THEN "chg" MATCH_MP_TAC
    THEN FIRST_ASSUM ACCEPT_TAC; USE_THEN "base" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN X_GEN_TAC
    `r:(R#num)#(num->(R#num)#num)` THEN DISCH_TAC THEN USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC
    o MATCH_MP th)) THEN SIMP_TAC[]]; REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; LE_REFL]]; MAP_EVERY
    X_GEN_TAC [`r:(R#num)#(num->(R#num)#num)`; `d:D`] THEN DISCH_TAC THEN SUBGOAL_THEN `FST (FST
    (r:(R#num)#(num->(R#num)#num))) IN tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom)`
    ASSUME_TAC THENL [USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[];
    ALL_TAC] THEN ASM_CASES_TAC `d IN tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)`
    THENL [USE_THEN "chb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_ABS_0] THEN SIMP_TAC[INT_POW_LE; INT_ARITH `&0:int <= &2`]]; MAP_EVERY X_GEN_TAC
    [`r:(R#num)#(num->(R#num)#num)`; `d:D`] THEN STRIP_TAC THEN USE_THEN "chD" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[]; USE_THEN "dim" (fun d -> USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [d] []))]);
    (REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_EMITS_SOCKET_CHARGE THEN REPEAT
    CONJ_TAC THENL [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_sock; tr_tensor_diagonal_env_sock] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN REWRITE_TAC[ARITH] THEN
    USE_THEN "self" (MP_TAC o REWRITE_RULE[ETA_AX]) THEN REWRITE_TAC[ETA_AX]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN REWRITE_TAC[ARITH] THEN USE_THEN
    "nbr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]; MAP_EVERY X_GEN_TAC
    [`r:(R#num)#(num->(R#num)#num)`; `p:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_sock; tr_tensor_diagonal_env_sock] THEN
    ONCE_REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_loom_cut_params_color;
    tr_tensor_diagonal_loom_cut_params_alphabet; IN_CROSS_FST_SND; tr_tensor_diagonal_port;
    IN_ELIM_THM] THEN USE_THEN "mem" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:num`))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ARITH_TAC])]]; (USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [] []))]; (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO THEN EXISTS_TAC `1 + 1` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_INL THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC `\(p:(num->bool)#bool) b.
    tr_tensor_diagonal_post_at (T,p) (-- &1) b + tr_tensor_diagonal_post_at (F,p) (--(-- &1)) b`
    THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD THEN REWRITE_TAC[ETA_AX]
    THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE THEN REPEAT CONJ_TAC
    THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ID; ARITH]; X_GEN_TAC `p:(num->bool)#bool` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tr_tensor_diagonal_loom_receipt; IN_CROSS_FST_SND; IN_UNIV]
    THEN SIMP_TAC[]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST]; REWRITE_TAC[] THEN CONV_TAC
    INT_REDUCE_CONV; ARITH_TAC]; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE THEN REPEAT
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ID; ARITH]; X_GEN_TAC `p:(num->bool)#bool` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tr_tensor_diagonal_loom_receipt; IN_CROSS_FST_SND; IN_UNIV]
    THEN SIMP_TAC[]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST]; REWRITE_TAC[] THEN CONV_TAC
    INT_REDUCE_CONV; ARITH_TAC]]; REWRITE_TAC[tr_tensor_diagonal_loom_ticket]]; USE_THEN "scale"
    (fun th -> DIAG_BOUND_TAC th [] [])])]);;

let TR_TENSOR_DIAGONAL_PHASE_A_SPEED_LOOM_CLEAN = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (rowc:(R->bool)#(B->bool)#(R->B->bool)).
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_fast s L rowc /\ tr_tensor_diagonal_loom_regular s
         L
     ==> ?L':(D,R)tr_tensor_diagonal_loom.
           tr_tensor_diagonal_loom s L' /\ tr_tensor_diagonal_loom_fast s L' rowc /\
           tr_tensor_diagonal_loom_regular s L' /\
           (!x. tr_tensor_diagonal_loom_val s L' x = tr_tensor_diagonal_loom_val s L x) /\
           (!r d. r IN tr_tensor_diagonal_loom_R L' /\ ~(d IN tr_tensor_diagonal_loom_D L')
                  ==> tr_tensor_diagonal_loom_charge L' r d = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_loom (tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom))
                (tr_tensor_diagonal_loom_test L) (tr_tensor_diagonal_loom_mark L)
                    (tr_tensor_diagonal_loom_label L)
                (tr_tensor_diagonal_loom_D L)
                (\r d. if d IN tr_tensor_diagonal_loom_D L then tr_tensor_diagonal_loom_charge L r d else &0)
                (tr_tensor_diagonal_loom_exp L) (tr_tensor_diagonal_loom_weight L)` THEN
  ABBREV_TAC `L' = tr_tensor_diagonal_mk_loom (tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom))
                (tr_tensor_diagonal_loom_test L) (tr_tensor_diagonal_loom_mark L)
                    (tr_tensor_diagonal_loom_label L)
                (tr_tensor_diagonal_loom_D L)
                (\r d. if d IN tr_tensor_diagonal_loom_D L then tr_tensor_diagonal_loom_charge L r d else &0)
                (tr_tensor_diagonal_loom_exp L) (tr_tensor_diagonal_loom_weight L)` THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_loom_R (L':(D,R)tr_tensor_diagonal_loom) = tr_tensor_diagonal_loom_R L /\
    tr_tensor_diagonal_loom_test L' = tr_tensor_diagonal_loom_test L /\
    tr_tensor_diagonal_loom_mark L' = tr_tensor_diagonal_loom_mark L /\
    tr_tensor_diagonal_loom_label L' = tr_tensor_diagonal_loom_label L /\
    tr_tensor_diagonal_loom_D L' = tr_tensor_diagonal_loom_D L /\
    (!r d. tr_tensor_diagonal_loom_charge L' r d =
           if d IN tr_tensor_diagonal_loom_D L then tr_tensor_diagonal_loom_charge L r d else &0) /\
    tr_tensor_diagonal_loom_exp L' = tr_tensor_diagonal_loom_exp L /\
    tr_tensor_diagonal_loom_weight L' = tr_tensor_diagonal_loom_weight L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_loom_R; tr_tensor_diagonal_loom_test;
     tr_tensor_diagonal_loom_mark;
     tr_tensor_diagonal_loom_label; tr_tensor_diagonal_loom_D; tr_tensor_diagonal_loom_charge;
     tr_tensor_diagonal_loom_exp; tr_tensor_diagonal_loom_weight];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x m. tr_tensor_diagonal_loom_valid s (L':(D,R)tr_tensor_diagonal_loom) x m <=>
                      tr_tensor_diagonal_loom_valid s (L:(D,R)tr_tensor_diagonal_loom) x m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_loom_valid; tr_tensor_diagonal_loom_checks;
      tr_tensor_diagonal_loom_inputs; tr_tensor_diagonal_loom_weavable;
      tr_tensor_diagonal_loom_woven];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(V:num->bool) G f. tr_tensor_diagonal_loom_neat s (L':(D,R)tr_tensor_diagonal_loom) V G f <=>
                                   tr_tensor_diagonal_loom_neat s (L:(D,R)tr_tensor_diagonal_loom) V G f`
                                       ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_loom_neat; tr_tensor_diagonal_loom_woven]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_loom s (L:(D,R)tr_tensor_diagonal_loom)` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_loom];
    UNDISCH_TAC `tr_tensor_diagonal_loom_fast s (L:(D,R)tr_tensor_diagonal_loom)
        (rowc:(R->bool)#(B->bool)#(R->B->bool))` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_loom_fast];
    UNDISCH_TAC `tr_tensor_diagonal_loom_regular s (L:(D,R)tr_tensor_diagonal_loom)` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_loom_regular];
    ASM_REWRITE_TAC[tr_tensor_diagonal_loom_val; tr_tensor_diagonal_loom_config] THEN GEN_TAC THEN AP_TERM_TAC
        THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_loom_term];
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_LOOM_EXISTS_SOUP = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (rowc:(R->bool)#(B->bool)#(R->B->bool)).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_loom s L /\
     tr_tensor_diagonal_loom_fast s L rowc /\ tr_tensor_diagonal_loom_regular s L
     ==> ?A:(num,num,num)tr_tensor_diagonal_soup.
           tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_soup_small_a s A /\
           tr_tensor_diagonal_soup_fast_a s A /\
           !x. tr_tensor_diagonal_soup_val s A x = tr_tensor_diagonal_loom_val s L x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_SPEED_LOOM_CLEAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L':(D,R)tr_tensor_diagonal_loom`
    (CONJUNCTS_THEN2 (LABEL_TAC "loom'") (CONJUNCTS_THEN2 (LABEL_TAC "fast'")
      (CONJUNCTS_THEN2 (LABEL_TAC "reg'") (CONJUNCTS_THEN2 (LABEL_TAC "val'") (LABEL_TAC "chD")))))) THEN
  MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MESO THEN
  DISCH_THEN(MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `P0:(num)tr_tensor_diagonal_meso_scheme`) THEN
  USE_THEN "fast'" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_loom_fast]) THEN
  SUBGOAL_THEN `2 EXP tr_tensor_diagonal_codec_len (rowc:(R->bool)#(B->bool)#(R->B->bool)) <=
                tr_tensor_diagonal_scale_meso_names s` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_scale_meso_names; LE_EXP;
     TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_LEN; tr_tensor_diagonal_scale_loom_budget];
    ALL_TAC] THEN
  ABBREV_TAC `P = tr_tensor_diagonal_loom_mk_cut_params (P0:(num)tr_tensor_diagonal_meso_scheme)
                    (tr_tensor_diagonal_codec_embed_fin (rowc:(R->bool)#(B->bool)#(R->B->bool))
                       (tr_tensor_diagonal_scale_meso_names s))` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_loom_cut_params_sep (P:(R,num)tr_tensor_diagonal_loom_cut_params) = P0 /\
                (!r. tr_tensor_diagonal_loom_cut_params_name P r =
                     tr_tensor_diagonal_codec_embed_fin (rowc:(R->bool)#(B->bool)#(R->B->bool))
                       (tr_tensor_diagonal_scale_meso_names s) r)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_sep;
       tr_tensor_diagonal_loom_cut_params_name];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_loom_cut_params s (L':(D,R)tr_tensor_diagonal_loom)
                  (P:(R,num)tr_tensor_diagonal_loom_cut_params)` (LABEL_TAC "cut") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EMBED_FIN; tr_tensor_diagonal_loom_cut_params];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
                 `tr_tensor_diagonal_loom_cut_params_soup s (L':(D,R)tr_tensor_diagonal_loom)
                    (P:(R,num)tr_tensor_diagonal_loom_cut_params)`] TR_TENSOR_DIAGONAL_SOUP_TO_NUM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(num,num,num)tr_tensor_diagonal_soup` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A:(num,num,num)tr_tensor_diagonal_soup` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SMALL_A THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tr_tensor_diagonal_soup_fast_a] THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `L':(D,R)tr_tensor_diagonal_loom`;
                   `rowc:(R->bool)#(B->bool)#(R->B->bool)`;
                   `P:(R,num)tr_tensor_diagonal_loom_cut_params`]
      TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CUT_FAST_DATA) THEN
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_OF_DATA;
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VAL]]);;
