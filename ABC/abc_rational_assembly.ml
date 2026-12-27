(* ========================================================================= *)
(* The finite-list reduction (section 4): ABC_RATIONAL_FORBIDDEN, that no    *)
(* list of abc_rational_param_length P bad triples is spaced, follows from   *)
(* the integer obstruction, the target lemma of section 3, the probe lemma,  *)
(* the residual lemma and the split lemma. Encode each bad triple by a code  *)
(* and a point, keep a sublist with constant code, select simultaneous       *)
(* targets, build a seed from the selected list, and contradict the          *)
(* obstruction with the integral probes and the certificates from the        *)
(* residuals.                                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The interfaces as in ABC/abc_rational_integer_obstruction.ml,           *)
(*   ABC/abc_vanishing_statement.ml, ABC/abc_rational_probe.ml,              *)
(*   ABC/abc_rational_residual.ml, ABC/abc_rational_split.ml. The lemmas     *)
(*   are used at the types of the axis and the labels: the target lemma at   *)
(*   the index type num and the field type int (the indices l < 3, the       *)
(*   field integer_mod_ring p), the residual lemma and the split lemma at    *)
(*   V = idx, I = num (variables of the axis, labels i < N).                 *)
(* - None of the five lemmas is an antecedent of ABC_RATIONAL_FORBIDDEN (no  *)
(*   constant names its statement; encoding:                                 *)
(*   ABC/abc_rational_list_bound.ml). The lemmas are cited as theorems:      *)
(*   the integer obstruction                                                 *)
(*   ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION of               *)
(*   ABC/abc_rational_transfer.ml (which this file therefore also needs)     *)
(*   and ABC_RATIONAL_PROBE_LEMMA (both in ABC_RATIONAL_FORBIDDEN),          *)
(*   ABC_RATIONAL_RESIDUAL_OF_STABILITY and ABC_RATIONAL_SPLIT_LEMMA (both   *)
(*   in ABC_RATIONAL_ASSEMBLY_CERTIFICATE; the file also needs               *)
(*   ABC/abc_rational_probes_main.ml, ABC/abc_rational_split.ml and          *)
(*   ABC/abc_rational_residual.ml), and the target lemma inside              *)
(*   ABC_RATIONAL_PARAM_SELECT_TARGETS of ABC/abc_rational_selection.ml.     *)
(* - Internal: ABC_RATIONAL_ASSEMBLY_CERTIFICATE (the certificates from the  *)
(*   residuals) and ABC_RATIONAL_ASSEMBLY_SEED (the seed of the selected     *)
(*   list: Witt length s, axis abc_rational_param_axis P, Q = k^3, digit     *)
(*   parameter k, heights H of the triples).                                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_selection.ml";;
needs "ABC/abc_rational_probe.ml";;
needs "ABC/abc_rational_integer_obstruction.ml";;
needs "ABC/abc_rational_residual_lemma.ml";;
needs "ABC/abc_rational_splitting.ml";;
needs "ABC/abc_rational_probes_main.ml";;
needs "ABC/abc_rational_split.ml";;
needs "ABC/abc_rational_residual.ml";;
needs "ABC/abc_rational_transfer.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_ASSEMBLY_CODE = prove
 (`!P. FINITE (abc_rational_param_code P) /\
       ~(abc_rational_param_code P = {}) /\
       CARD (abc_rational_param_code P) <=
       (abc_rational_param_k P + 1) EXP (3 * abc_rational_param_e P)`,
  GEN_TAC THEN
  ABBREV_TAC `D = {l:num | l < 3} CROSS {x:num | x < abc_rational_param_e P}` THEN
  ABBREV_TAC
   `FS = {g:num#num->num | (!q. q IN D ==> g q IN {j | j < abc_rational_param_k P + 1}) /\
                           (!q. ~(q IN D) ==> g q = 0)}` THEN
  SUBGOAL_THEN `(FS:(num#num->num)->bool) HAS_SIZE (abc_rational_param_k P + 1) EXP (3 * abc_rational_param_e P)`
  ASSUME_TAC THENL
   [EXPAND_TAC "FS" THEN MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT] THEN EXPAND_TAC "D" THEN
    MATCH_MP_TAC HAS_SIZE_CROSS THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_rational_param_code P = IMAGE (\g l x. g (l,x)) (FS:(num#num->num)->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; abc_rational_param_code; IN_ELIM_THM] THEN
    X_GEN_TAC `c:num->num->num` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `\q:num#num. (c:num->num->num) (FST q) (SND q)` THEN
      REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "FS" THEN ASM_SMT_TAC[IN_CROSS];
      DISCH_THEN(X_CHOOSE_THEN `g:num#num->num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
      UNDISCH_TAC `(g:num#num->num) IN (FS:(num#num->num)->bool)` THEN EXPAND_TAC "FS" THEN
      ASM_SMT_TAC[IN_CROSS]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `\q:num#num. 0` THEN
    EXPAND_TAC "FS" THEN SIMP_TAC[IN_ELIM_THM; ARITH_RULE `0 < k + 1`];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[CARD_IMAGE_LE]]);;

let ABC_RATIONAL_ASSEMBLY_INJ_IDX = prove
 (`!s:A->bool. FINITE s ==> ?f:A->idx. !x y. x IN s /\ y IN s /\ f x = f y ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `ixnums (CARD(s:A->bool))`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; LE_REFL] THEN
  MESON_TAC[]);;

let ABC_RATIONAL_ASSEMBLY_FINITE_AXIS = prove
 (`!P. FINITE (abc_rational_param_axis P) /\
       ~(abc_rational_param_axis P = {})`,
  ASM_SMT_TAC[abc_rational_param_axis; TR_BASIC_FINITE_IXOPTION; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; ixoption]);;

let ABC_RATIONAL_ASSEMBLY_CERTIFICATE = prove
 (`!P p Fm (labs:num->bool) (t:num->num#num#num) (z:num->idx->int) i0 Td.
        abc_rational_param P /\ prime p /\ ~(p = 2) /\
        abc_rational_param_e P < p /\
        abc_rational_form (abc_rational_param_axis P) (abc_rational_param_e P) Fm /\
        (!i. i IN labs
             ==> !l. l < 3
                     ==> poly_evaluate integer_ring
                           (abc_rational_form_a (abc_rational_param_e P) Fm l) (z i) =
                         &(abc_rational_triple_val (t i) l)) /\
        (!i. i IN labs ==> abc_rational_triple (t i)) /\
        i0 IN labs /\
        abc_rational_param_ready P p
          (abc_rational_from_dir (abc_witt_w p (abc_rational_param_s P)
                                    (integer_mod_ring p))) (t i0) /\
        CARD (abc_rational_param_axis P) <= Td /\
        (abc_rational_param_s P EXP 6) divides Td
        ==> abc_has_cert (integer_mod_ring p) p (abc_rational_param_s P)
              (abc_rational_param_axis P) labs {l | l < 3}
              (abc_rational_form_row (abc_rational_param_axis P)
                 (abc_rational_param_e P) Fm (abc_rational_param_eps P) Td
                 (abc_rational_param_j P Td))
              (tr_poly_action_mon (abc_rational_param_axis P)
                 (abc_rational_param_j P Td))
              (\i j. ring_of_int (abc_witt_w p (abc_rational_param_s P)
                                    (integer_mod_ring p)) (z i j))
              (\i l r c. ring_of_int (integer_mod_ring p)
                           (abc_rational_form_s (abc_rational_param_e P) Fm
                              (abc_rational_param_eps P) Td
                              (abc_rational_param_j P Td) (z i) l r c))
              0 i0
              (&(abc_rational_param_s P) pow 2 *
               (&Td * &p pow (abc_rational_param_s P - 1)))
              (abc_rational_param_rho P *
               (&Td * &p pow (abc_rational_param_s P - 1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(abc_rational_param_s P = 0) /\ 3 <= abc_rational_param_s P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PARAM_S_LOWER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= abc_rational_param_rho P /\ abc_rational_param_rho P <= &1 /\
    &(abc_rational_param_s P) * abc_rational_param_rho P <=
    abc_rational_param_eps P / &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PARAM_RHO_SMALL; ABC_RATIONAL_PARAM_RHO_LE; ABC_RATIONAL_PARAM_RHO_POS;
     abc_rational_param];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:idx`,`:V`; `:num`,`:I`] ABC_RATIONAL_SPLIT_LEMMA) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:num`; `abc_rational_param_s P`; `abc_rational_param_axis P`;
    `labs:num->bool`; `abc_rational_param_e P`; `Fm:(idx)abc_rational_form`;
    `abc_rational_param_eps P`; `abc_rational_param_rho P`; `Td:num`;
    `z:num->idx->int`; `i0:num`]) THEN
  REWRITE_TAC[GSYM abc_rational_param_j] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ABC_RATIONAL_ASSEMBLY_FINITE_AXIS] THEN
  MP_TAC(INST_TYPE [`:idx`,`:V`; `:num`,`:I`]
    ABC_RATIONAL_RESIDUAL_OF_STABILITY) THEN
  DISCH_THEN(MP_TAC o SPECL [`p:num`; `abc_rational_param_s P`;
                             `abc_rational_param_eps P`; `abc_rational_param_rho P`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`abc_rational_param_axis P`; `labs:num->bool`;
                             `abc_rational_param_e P`; `Td:num`;
                             `Fm:(idx)abc_rational_form`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:num->idx->int`; `i0:num`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[abc_rational_triple; abc_rational_triple_val];
    ALL_TAC] THEN
  UNDISCH_TAC `abc_rational_param_ready P p
          (abc_rational_from_dir (abc_witt_w p (abc_rational_param_s P)
                                    (integer_mod_ring p))) (t (i0:num))` THEN
  ASM_SIMP_TAC[abc_rational_param_ready; ARITH; RING_OF_INT_OF_NUM; abc_rational_triple_val]);;

let ABC_RATIONAL_ASSEMBLY_SEED = prove
 (`!P (t:num->num#num#num) (z:num->idx->int).
        abc_rational_param P /\ abc_rational_param_in_scale P /\
        CARD (abc_rational_param_axis P) <= abc_rational_param_k P EXP 2 /\
        (!i. i < abc_scale_big_n (abc_rational_param_scale P)
             ==> abc_rational_triple (t i) /\ abc_rational_param_bad P (t i)) /\
        abc_rational_param_spaced P
          (abc_scale_big_n (abc_rational_param_scale P)) t /\
        (!i x. i < abc_scale_big_n (abc_rational_param_scale P) /\
               x IN abc_rational_param_axis P
               ==> abs(real_of_int(z i x)) <=
                   exp(&2 * abc_rational_triple_h (t i) /
                       &(abc_rational_param_k P)))
        ==> abc_seed (abc_rational_param_scale P)
              (abc_seed_mk (abc_rational_param_s P) (abc_rational_param_axis P)
                 (abc_rational_param_k P EXP 3) (&(abc_rational_param_k P)) z
                 (\i. abc_rational_triple_h (t i)))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_rational_param_scale]) THEN
  REWRITE_TAC[abc_seed; abc_seed_s; abc_seed_axis; abc_seed_q; abc_seed_k; abc_seed_z; abc_seed_h;
    abc_rational_param_scale; abc_scale_s; abc_scale_n; ABC_RATIONAL_ASSEMBLY_FINITE_AXIS;
    REAL_LE_REFL] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_S_LOWER) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_K_LOWER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `10 EXP 6 <= abc_rational_param_s P /\ 10 <= abc_rational_param_k P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ASSUME `abc_rational_param_in_scale P`) THEN
  REWRITE_TAC[abc_rational_param_in_scale] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abc_rational_param_k P EXP 2 <= abc_rational_param_k P EXP 3`
  ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `10 EXP 3` THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[EXP_EXP];
    ASM_ARITH_TAC;
    REWRITE_TAC[EXP_EXP; ARITH; DIVIDES_REFL];
    ASM_SMT_TAC[abc_rational_param_bad; REAL_OF_NUM_POW];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "abc_rational_param_bad")) (concl th))) THEN
    ASM_REWRITE_TAC[abc_rational_param_bad] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&(abc_rational_param_k P) pow 3` THEN
    ASM_REWRITE_TAC[REAL_ARITH `k pow 3 = k * k pow 2`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `&(CARD (abc_rational_param_axis P))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `&0 < &(CARD (abc_rational_param_axis P))` ASSUME_TAC THENL
       [SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0;
          ABC_RATIONAL_ASSEMBLY_FINITE_AXIS];
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_EXP_LE_X; EXP_LOG];
      ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]];
    ASM_SMT_TAC[abc_rational_param_spaced; abc_rational_param_scale]]);;

let ABC_RATIONAL_ASSEMBLY_ROW_COL = prove
 (`!(vs:V->bool) E Fm eps Td J.
        FINITE vs
        ==> FINITE (abc_rational_form_row vs E Fm eps Td J) /\
            ~(abc_rational_form_row vs E Fm eps Td J = {}) /\
            FINITE (tr_poly_action_mon vs J) /\
            ~(tr_poly_action_mon vs J = {})`,
  ASM_SMT_TAC[TR_POLY_ACTION_MON_FINITE; ABC_RATIONAL_PROBES_ROW_FINITE;
    ABC_RATIONAL_PROBES_MON_CARD_POS; CARD_EQ_0]);;

let ABC_RATIONAL_FORBIDDEN = prove
 (`!P. abc_rational_param P /\ abc_rational_param_in_scale P
        ==> !t:num->num#num#num.
              (!i. i < abc_rational_param_length P
                   ==> abc_rational_triple (t i) /\
                       abc_rational_param_bad P (t i))
             ==> ~abc_rational_param_spaced P (abc_rational_param_length P) t`,
  X_GEN_TAC `P:real#num#num` THEN STRIP_TAC THEN
  X_GEN_TAC `t:num->num#num#num` THEN REPEAT DISCH_TAC THEN
  MP_TAC ABC_RATIONAL_PROBE_LEMMA THEN
  DISCH_THEN(MP_TAC o SPEC `P:real#num#num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Fs:(num->num->num)->(idx)abc_rational_form`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!i. ?cd (zz:idx->int).
        i < abc_rational_param_length P
        ==> cd IN abc_rational_param_code P /\
            abc_rational_param_encodes P (Fs cd) zz (t i)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `code:num->num->num->num`
      (X_CHOOSE_TAC `zz:num->idx->int`))] THEN
  ABBREV_TAC `N = abc_scale_big_n (abc_rational_param_scale P)` THEN
  ABBREV_TAC `X = abc_rational_param_exclusions P` THEN
  MP_TAC(ISPECL [`abc_rational_param_code P`; `abc_rational_param_length P`;
                 `N + X:num`; `code:num->num->num->num`]
    ABC_RATIONAL_CONST_SUBLIST) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_ASSEMBLY_CODE; abc_rational_param_length; LE_MULT_RCANCEL];
    DISCH_THEN(X_CHOOSE_THEN `e:num->num` (X_CHOOSE_THEN `c0:num->num->num`
      STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`P:real#num#num`; `N:num`; `\i:num. (t:num->num#num#num) ((e:num->num) i)`;
                 `\p:num. abc_rational_from_dir
                            (abc_witt_w p (abc_rational_param_s P) (integer_mod_ring p))`]
    ABC_RATIONAL_PARAM_SELECT_TARGETS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_FROM_DIR_IN; abc_rational_param_spaced;
     ABC_RATIONAL_FROM_DIR_RIGHT_INVERSE];
    DISCH_THEN(X_CHOOSE_THEN `g:num->num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!i. i < N
        ==> abc_rational_triple ((t:num->num#num#num) (e((g:num->num) i))) /\
            abc_rational_param_bad P (t (e (g i))) /\
            abc_rational_param_encodes P (Fs (c0:num->num->num))
              ((zz:num->idx->int) (e (g i))) (t (e (g i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:real#num#num`;
                `\i. (t:num->num#num#num) ((e:num->num) ((g:num->num) i))`;
                `\i. (zz:num->idx->int) ((e:num->num) ((g:num->num) i))`]
    ABC_RATIONAL_ASSEMBLY_SEED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[abc_rational_param_encodes; abc_rational_param_spaced];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION THEN
  DISCH_THEN(MP_TAC o SPECL
   [`abc_rational_param_scale P`;
    `abc_seed_mk (abc_rational_param_s P) (abc_rational_param_axis P)
       (abc_rational_param_k P EXP 3) (&(abc_rational_param_k P))
       (\i. (zz:num->idx->int) ((e:num->num) ((g:num->num) i)))
       (\i. abc_rational_triple_h ((t:num->num#num#num) (e (g i))))`]) THEN
  ASM_SIMP_TAC[ABC_RATIONAL_PARAM_SCALE; abc_seed_s; abc_seed_axis; abc_seed_z; abc_seed_h] THEN
  EXISTS_TAC `abc_rational_param_k P EXP 5` THEN X_GEN_TAC `N0:num` THEN
  EXISTS_TAC `abc_rational_param_s P EXP 6 *
              (N0 + abc_rational_param_k P EXP 2 + 1)` THEN
  ABBREV_TAC `Td = abc_rational_param_s P EXP 6 *
                   (N0 + abc_rational_param_k P EXP 2 + 1)` THEN
  SUBGOAL_THEN
   `N0 <= Td /\ abc_rational_param_k P EXP 2 <= Td /\
    (abc_rational_param_s P EXP 6) divides Td`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Td" THEN
    REWRITE_TAC[NUMBER_RULE `!a x:num. a divides a * x`] THEN
    MATCH_MP_TAC(ARITH_RULE
     `1 * (n + k + 1) <= a * (n + k + 1)
      ==> n <= a * (n + k + 1) /\ k <= a * (n + k + 1)`) THEN
    ASM_SMT_TAC[LE_MULT_RCANCEL; EXP_EQ_0; ABC_RATIONAL_PARAM_S_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abc_rational_param_fits P (Fs (c0:num->num->num)) Td` MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[abc_rational_param_fits] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_rational_param_axis P`; `abc_rational_param_e P`;
                 `(Fs:(num->num->num)->(idx)abc_rational_form) c0`;
                 `abc_rational_param_eps P`; `Td:num`; `abc_rational_param_j P Td`]
    ABC_RATIONAL_ASSEMBLY_ROW_COL) THEN
  REWRITE_TAC[ABC_RATIONAL_ASSEMBLY_FINITE_AXIS] THEN STRIP_TAC THEN
  ABBREV_TAC `R0 = abc_rational_form_row (abc_rational_param_axis P)
                     (abc_rational_param_e P) ((Fs:(num->num->num)->(idx)abc_rational_form) c0)
                     (abc_rational_param_eps P) Td (abc_rational_param_j P Td)` THEN
  ABBREV_TAC `C0 = tr_poly_action_mon (abc_rational_param_axis P)
                     (abc_rational_param_j P Td)` THEN
  MP_TAC(ISPEC `R0:num#(idx->num)->bool` ABC_RATIONAL_ASSEMBLY_INJ_IDX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `fr:num#(idx->num)->idx`) THEN
  MP_TAC(ISPEC `C0:(idx->num)->bool` ABC_RATIONAL_ASSEMBLY_INJ_IDX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `fc:(idx->num)->idx`) THEN
  EXISTS_TAC `IMAGE (fr:num#(idx->num)->idx) R0` THEN
  EXISTS_TAC `IMAGE (fc:(idx->num)->idx) C0` THEN
  EXISTS_TAC
   `\i l (r':idx) (c':idx).
      abc_rational_form_s (abc_rational_param_e P)
        ((Fs:(num->num->num)->(idx)abc_rational_form) c0)
        (abc_rational_param_eps P) Td (abc_rational_param_j P Td)
        ((zz:num->idx->int) ((e:num->num) ((g:num->num) i))) l
        (@r. r IN R0 /\ (fr:num#(idx->num)->idx) r = r')
        (@c. c IN C0 /\ (fc:(idx->num)->idx) c = c')` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  SUBGOAL_THEN
   `!r c. r IN R0 /\ c IN C0
          ==> (@r'. r' IN R0 /\ (fr:num#(idx->num)->idx) r' = fr r) = r /\
              (@c'. c' IN C0 /\ (fc:(idx->num)->idx) c' = fc c) = c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (fr:num#(idx->num)->idx) R0) = CARD R0 /\
                CARD (IMAGE (fc:(idx->num)->idx) C0) = CARD C0`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&(abc_rational_param_k P) pow 5 + log(&(CARD(C0:(idx->num)->bool)))` THEN
    ASM_REWRITE_TAC[REAL_LE_RADD; abc_rational_param_scale; abc_scale_n; REAL_OF_NUM_POW;
      REAL_OF_NUM_LE; LE_EXP; ARITH; COND_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_RATIONAL_GOOD_PROBE_RELABEL THEN
    EXISTS_TAC
     `\l r c. abc_rational_form_s (abc_rational_param_e P)
                ((Fs:(num->num->num)->(idx)abc_rational_form) c0)
                (abc_rational_param_eps P) Td (abc_rational_param_j P Td)
                ((zz:num->idx->int) ((e:num->num) ((g:num->num) i))) l r c` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "abc_rational_param_encodes")) (concl th) &&
        can (find_term ((=) `c0:num->num->num`)) (concl th))) THEN
      ASM_REWRITE_TAC[abc_rational_param_encodes] THEN
      DISCH_THEN(MP_TAC o SPEC `Td:num` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                 CONJUNCT2) THEN
      ASM_REWRITE_TAC[abc_scale_zeta; abc_rational_param_scale; abc_scale_s]];
    ALL_TAC] THEN
  X_GEN_TAC `N1:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + abc_rational_param_e P + 1` o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "abc_rational_param_ready")) (concl th) &&
      is_forall (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `target:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_RATIONAL_HAS_CERT_RELABEL_RC THEN
  EXISTS_TAC
   `\i l r c. ring_of_int (integer_mod_ring p)
                (abc_rational_form_s (abc_rational_param_e P)
                   ((Fs:(num->num->num)->(idx)abc_rational_form) c0)
                   (abc_rational_param_eps P) Td (abc_rational_param_j P Td)
                   ((zz:num->idx->int) ((e:num->num) ((g:num->num) i))) l r c)` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ARITH; abc_scale_cstar; abc_scale_rho; abc_rational_param_scale;
    abc_scale_s; GSYM abc_rational_param_rho] THEN
  MP_TAC(ISPECL [`P:real#num#num`; `p:num`;
                 `(Fs:(num->num->num)->(idx)abc_rational_form) c0`;
                 `{i:num | i < N}`;
                 `\i. (t:num->num#num#num) ((e:num->num) ((g:num->num) i))`;
                 `\i. (zz:num->idx->int) ((e:num->num) ((g:num->num) i))`;
                 `target:num`; `Td:num`] ABC_RATIONAL_ASSEMBLY_CERTIFICATE) THEN
  ASM_SMT_TAC[abc_rational_param_encodes]);;
