(* ------------------------------------------------------------------------- *)
(* From map sums to a multiset format: a loom specifies a sum over multisets *)
(* of vertex labels that can be woven into a map passing radius-one checks,  *)
(* with additive constraints (inputs represented once by marked labels,      *)
(* charges, size, exponent). For regular looms (each valid multiset is woven *)
(* uniquely by an injective, connected, sparse map) adding the mesoscopic    *)
(* separator certificate gives a phase A soup with the same value            *)
(* (TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VAL) and the bounds              *)
(* tr_tensor_diagonal_soup_small_a                                           *)
(* (TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SMALL_A).                             *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_soup.ml,               *)
(* Tensor/tr_tensor_diagonal_grammar_socket.ml,                              *)
(* Tensor/tr_tensor_diagonal_meso_spec.ml and                                *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml):                             *)
(* - A loom is a define_type record over the type R of the vertex labels     *)
(*   and the charge dimension type D (type (D,R)tr_tensor_diagonal_loom)     *)
(*   with the finite sets tr_tensor_diagonal_loom_R and                      *)
(*   tr_tensor_diagonal_loom_D of the labels and the charge dimensions;      *)
(*   validity tr_tensor_diagonal_loom s L: finiteness, the values of         *)
(*   tr_tensor_diagonal_loom_label L in pid x bool, the weights bounded by   *)
(*   1. The scale only enters through the label typing, so the record does   *)
(*   not carry it.                                                           *)
(* - Multisets are count functions; tr_tensor_diagonal_loom_checks includes  *)
(*   that the multiset is over tr_tensor_diagonal_loom_R L and quantifies    *)
(*   the charge condition over tr_tensor_diagonal_loom_D L;                  *)
(*   tr_tensor_diagonal_loom_config s L x is the set of valid multisets,     *)
(*   tr_tensor_diagonal_loom_val its finite real sum.                        *)
(* - tr_tensor_diagonal_loom_weavable and tr_tensor_diagonal_loom_regular    *)
(*   quantify over finite vertex sets of numbers, with the typing            *)
(*   f v IN tr_tensor_diagonal_loom_R L and the map validity                 *)
(*   (tr_tensor_diagonal_map V G).                                           *)
(*   tr_tensor_diagonal_loom_neat takes the vertex set; its uniqueness       *)
(*   condition compares maps on the darts of V among valid maps H.           *)
(* - The cut parameters (a mesoscopic scheme and names of the labels) are a  *)
(*   define_type record (type (R,X)tr_tensor_diagonal_loom_cut_params, X     *)
(*   the alphabet type of the scheme) with validity                          *)
(*   tr_tensor_diagonal_loom_cut_params s L P (scheme valid, names below     *)
(*   tr_tensor_diagonal_scale_meso_names s and injective on the labels).     *)
(*   The colors and the rows are sets                                        *)
(*   (tr_tensor_diagonal_loom_cut_params_color,                              *)
(*   tr_tensor_diagonal_loom_cut_params_row: canonical environments of       *)
(*   colors passing tr_tensor_diagonal_loom_cut_params_good);                *)
(*   tr_tensor_diagonal_loom_cut_params_base,                                *)
(*   tr_tensor_diagonal_loom_cut_params_key,                                 *)
(*   tr_tensor_diagonal_loom_cut_params_sock and                             *)
(*   tr_tensor_diagonal_loom_cut_params_label are functions on               *)
(*   environments.                                                           *)
(* - The receipts are the set tr_tensor_diagonal_loom_receipt s. The soup    *)
(*   tr_tensor_diagonal_loom_cut_params_soup s L P is a soup record of       *)
(*   Tensor/tr_tensor_diagonal_soup.ml over rows of type                     *)
(*   (R#X)#(num->(R#X)#num), coordinates (receipts + (D + sockets of darts   *)
(*   of colors)) and keys num, with coordinate set the image of the          *)
(*   corresponding finite sets; its validity is                              *)
(*   TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID.                          *)
(* - Inputs x range over all functions (num->bool)->bool (values only        *)
(*   matter on the pids, as in tr_tensor_diagonal_soup_valid).               *)
(* - The validity of the scale is the hypothesis tr_tensor_diagonal_scale s  *)
(*   where bounds are used (TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SPARSE_RESULT *)
(*   and TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SMALL_A).                        *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 75 of the 79 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_meso_spec.ml";;
needs "Tensor/tr_tensor_diagonal_socket_charge.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Looms.                                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_scale_loom_cap = new_definition
 `tr_tensor_diagonal_scale_loom_cap s =
    tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 20)`;;

let tr_tensor_diagonal_loom_INDUCT,tr_tensor_diagonal_loom_RECURSION = define_type
 "tr_tensor_diagonal_loom =
    tr_tensor_diagonal_mk_loom (R->bool) (R#(num->R#num)->bool) (R->bool) (R->(num->bool)#bool)
      (D->bool) (R->D->int) (R->int) (R->int)";;

let tr_tensor_diagonal_loom_R = define
 `tr_tensor_diagonal_loom_R (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = rs`;;

let tr_tensor_diagonal_loom_test = define
 `tr_tensor_diagonal_loom_test (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = ts`;;

let tr_tensor_diagonal_loom_mark = define
 `tr_tensor_diagonal_loom_mark (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = mk`;;

let tr_tensor_diagonal_loom_label = define
 `tr_tensor_diagonal_loom_label (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = lb`;;

let tr_tensor_diagonal_loom_D = define
 `tr_tensor_diagonal_loom_D (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = ds`;;

let tr_tensor_diagonal_loom_charge = define
 `tr_tensor_diagonal_loom_charge (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = ch`;;

let tr_tensor_diagonal_loom_exp = define
 `tr_tensor_diagonal_loom_exp (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = ex`;;

let tr_tensor_diagonal_loom_weight = define
 `tr_tensor_diagonal_loom_weight (tr_tensor_diagonal_mk_loom (rs:R->bool) ts mk lb (ds:D->bool) ch ex wt) = wt`;;

let tr_tensor_diagonal_loom = new_definition
 `tr_tensor_diagonal_loom s (L:(D,R)tr_tensor_diagonal_loom) <=>
    FINITE (tr_tensor_diagonal_loom_R L) /\ FINITE (tr_tensor_diagonal_loom_D L) /\
    (!r. r IN tr_tensor_diagonal_loom_R L
         ==> FST (tr_tensor_diagonal_loom_label L r) IN tr_tensor_diagonal_scale_pid s) /\
    (!r. r IN tr_tensor_diagonal_loom_R L ==> abs (tr_tensor_diagonal_loom_weight L r) <= &1)`;;

let tr_tensor_diagonal_loom_woven = new_definition
 `tr_tensor_diagonal_loom_woven (L:(D,R)tr_tensor_diagonal_loom) (V:A->bool) G (f:A->R) <=>
    !v. v IN V ==> tr_tensor_diagonal_loom_test L (tr_tensor_diagonal_map_env G f v)`;;

let tr_tensor_diagonal_loom_weavable = new_definition
 `tr_tensor_diagonal_loom_weavable (L:(D,R)tr_tensor_diagonal_loom) m <=>
    ?(V:num->bool) (f:num->R) G.
      FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> f v IN tr_tensor_diagonal_loom_R L) /\
      tr_tensor_diagonal_multiset_tab V f = m /\ tr_tensor_diagonal_loom_woven L V G f`;;

let tr_tensor_diagonal_loom_inputs = new_definition
 `tr_tensor_diagonal_loom_inputs s (L:(D,R)tr_tensor_diagonal_loom) (x:(num->bool)->bool) m <=>
    tr_tensor_diagonal_mmap (tr_tensor_diagonal_loom_label L)
      (tr_tensor_diagonal_mfilter (tr_tensor_diagonal_loom_mark L) m) =
    tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_scale_pid s) (\p. p,x p)`;;

let tr_tensor_diagonal_loom_checks = new_definition
 `tr_tensor_diagonal_loom_checks s (L:(D,R)tr_tensor_diagonal_loom) (x:(num->bool)->bool) m <=>
    tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_R L) m /\
    tr_tensor_diagonal_loom_inputs s L x m /\
    (!d. d IN tr_tensor_diagonal_loom_D L
         ==> tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_loom_charge L r d) <= &0) /\
    tr_tensor_diagonal_mcard m <= tr_tensor_diagonal_scale_loom_cap s /\
    --(&(tr_tensor_diagonal_scale_D s)) <= tr_tensor_diagonal_misum m (tr_tensor_diagonal_loom_exp L) /\
    tr_tensor_diagonal_misum m (tr_tensor_diagonal_loom_exp L) <= &0`;;

let tr_tensor_diagonal_loom_valid = new_definition
 `tr_tensor_diagonal_loom_valid s (L:(D,R)tr_tensor_diagonal_loom) (x:(num->bool)->bool) m <=>
    tr_tensor_diagonal_loom_checks s L x m /\ tr_tensor_diagonal_loom_weavable L m`;;

let tr_tensor_diagonal_loom_config = new_definition
 `tr_tensor_diagonal_loom_config s (L:(D,R)tr_tensor_diagonal_loom) (x:(num->bool)->bool) =
    {m | tr_tensor_diagonal_loom_valid s L x m}`;;

let tr_tensor_diagonal_loom_term = new_definition
 `tr_tensor_diagonal_loom_term (L:(D,R)tr_tensor_diagonal_loom) m =
    &2 zpow tr_tensor_diagonal_misum m (tr_tensor_diagonal_loom_exp L) *
    real_of_int (tr_tensor_diagonal_miproduct m (tr_tensor_diagonal_loom_weight L))`;;

let tr_tensor_diagonal_loom_val = new_definition
 `tr_tensor_diagonal_loom_val s (L:(D,R)tr_tensor_diagonal_loom) (x:(num->bool)->bool) =
    sum (tr_tensor_diagonal_loom_config s L x) (tr_tensor_diagonal_loom_term L)`;;

let tr_tensor_diagonal_loom_neat = new_definition
 `tr_tensor_diagonal_loom_neat s (L:(D,R)tr_tensor_diagonal_loom) (V:A->bool) G (f:A->R) <=>
    tr_tensor_diagonal_loom_woven L V G f /\
    (!u v. u IN V /\ v IN V /\ f u = f v ==> u = v) /\
    (!H. tr_tensor_diagonal_map V H /\ tr_tensor_diagonal_loom_woven L V H f
         ==> !d. d IN tr_tensor_diagonal_dart V ==> H d = G d) /\
    tr_tensor_diagonal_map_preconn V G /\
    tr_tensor_diagonal_map_sparse V G (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_L s)`;;

let tr_tensor_diagonal_loom_regular = new_definition
 `tr_tensor_diagonal_loom_regular s (L:(D,R)tr_tensor_diagonal_loom) <=>
    !x m. tr_tensor_diagonal_loom_valid s L x m
          ==> ?(V:num->bool) (f:num->R) G.
                FINITE V /\ tr_tensor_diagonal_map V G /\
                (!v. v IN V ==> f v IN tr_tensor_diagonal_loom_R L) /\
                tr_tensor_diagonal_multiset_tab V f = m /\ tr_tensor_diagonal_loom_neat s L V G f`;;

(* ------------------------------------------------------------------------- *)
(* Cut parameters and the corresponding soup.                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_loom_cut_params_INDUCT,tr_tensor_diagonal_loom_cut_params_RECURSION = define_type
 "tr_tensor_diagonal_loom_cut_params =
    tr_tensor_diagonal_loom_mk_cut_params ((X)tr_tensor_diagonal_meso_scheme) (R->num)";;

let tr_tensor_diagonal_loom_cut_params_sep = define
 `tr_tensor_diagonal_loom_cut_params_sep
    (tr_tensor_diagonal_loom_mk_cut_params (sp:(X)tr_tensor_diagonal_meso_scheme) (nm:R->num)) = sp`;;

let tr_tensor_diagonal_loom_cut_params_name = define
 `tr_tensor_diagonal_loom_cut_params_name
    (tr_tensor_diagonal_loom_mk_cut_params (sp:(X)tr_tensor_diagonal_meso_scheme) (nm:R->num)) = nm`;;

let tr_tensor_diagonal_loom_cut_params = new_definition
 `tr_tensor_diagonal_loom_cut_params s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) <=>
    tr_tensor_diagonal_meso_scheme s (tr_tensor_diagonal_loom_cut_params_sep P) /\
    (!r. r IN tr_tensor_diagonal_loom_R L
         ==> tr_tensor_diagonal_loom_cut_params_name P r < tr_tensor_diagonal_scale_meso_names s) /\
    (!r r'. r IN tr_tensor_diagonal_loom_R L /\ r' IN tr_tensor_diagonal_loom_R L /\
            tr_tensor_diagonal_loom_cut_params_name P r = tr_tensor_diagonal_loom_cut_params_name P r'
            ==> r = r')`;;

let tr_tensor_diagonal_loom_cut_params_alphabet = new_definition
 `tr_tensor_diagonal_loom_cut_params_alphabet (P:(R,X)tr_tensor_diagonal_loom_cut_params) =
    tr_tensor_diagonal_sep_scheme_alphabet
      (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep P))`;;

let tr_tensor_diagonal_loom_cut_params_color = new_definition
 `tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) =
    tr_tensor_diagonal_loom_R L CROSS tr_tensor_diagonal_loom_cut_params_alphabet P`;;

let tr_tensor_diagonal_loom_cut_params_good = new_definition
 `tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params)
     (e:(R#X)#(num->(R#X)#num)) <=>
    tr_tensor_diagonal_loom_test L (tr_tensor_diagonal_env_map FST e) /\
    tr_tensor_diagonal_sep_scheme_test
      (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep P))
      (tr_tensor_diagonal_env_map (\a:R#X. tr_tensor_diagonal_loom_cut_params_name P (FST a),SND a) e)`;;

let tr_tensor_diagonal_loom_cut_params_row = new_definition
 `tr_tensor_diagonal_loom_cut_params_row (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) =
    {e | e IN tr_tensor_diagonal_env (tr_tensor_diagonal_loom_cut_params_color L P) /\
         tr_tensor_diagonal_loom_cut_params_good L P e}`;;

let tr_tensor_diagonal_loom_cut_params_base = new_definition
 `tr_tensor_diagonal_loom_cut_params_base (r:(R#X)#(num->(R#X)#num)) = FST (FST r)`;;

let tr_tensor_diagonal_loom_cut_params_key = new_definition
 `tr_tensor_diagonal_loom_cut_params_key (P:(R,X)tr_tensor_diagonal_loom_cut_params) (r:(R#X)#(num->(R#X)#num)) =
    tr_tensor_diagonal_sep_scheme_key
      (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep P)) (SND (FST r))`;;

let tr_tensor_diagonal_loom_cut_params_sock = new_definition
 `tr_tensor_diagonal_loom_cut_params_sock (r:(R#X)#(num->(R#X)#num)) = tr_tensor_diagonal_env_sock r`;;

let tr_tensor_diagonal_loom_cut_params_label = new_definition
 `tr_tensor_diagonal_loom_cut_params_label (r:(R#X)#(num->(R#X)#num)) = SND (FST r)`;;

let tr_tensor_diagonal_loom_receipt = new_definition
 `tr_tensor_diagonal_loom_receipt s = (:bool) CROSS (tr_tensor_diagonal_scale_pid s CROSS (:bool))`;;

let tr_tensor_diagonal_loom_ticket = new_definition
 `tr_tensor_diagonal_loom_ticket (j:int) (a:(num->bool)#bool) =
    \c. tr_tensor_diagonal_post_at (T,a) j c + tr_tensor_diagonal_post_at (F,a) (--j) c`;;

let tr_tensor_diagonal_loom_money = new_definition
 `tr_tensor_diagonal_loom_money (L:(D,R)tr_tensor_diagonal_loom) r =
    tr_tensor_diagonal_loom_ticket (if tr_tensor_diagonal_loom_mark L r then &1 else &0)
      (tr_tensor_diagonal_loom_label L r)`;;

let tr_tensor_diagonal_loom_cut_params_soup = new_definition
 `tr_tensor_diagonal_loom_cut_params_soup s (L:(D,R)tr_tensor_diagonal_loom)
     (P:(R,X)tr_tensor_diagonal_loom_cut_params) =
    tr_tensor_diagonal_mk_soup
      (tr_tensor_diagonal_loom_cut_params_row L P)
      (IMAGE INL (tr_tensor_diagonal_loom_receipt s) UNION
       IMAGE INR (IMAGE INL (tr_tensor_diagonal_loom_D L) UNION
                  IMAGE INR (tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P) CROSS
                             tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P))))
      {k:num | k < tr_tensor_diagonal_scale_meso_names s}
      (\r. tr_tensor_diagonal_sum_elim
             (tr_tensor_diagonal_loom_money L (tr_tensor_diagonal_loom_cut_params_base r))
             (tr_tensor_diagonal_sum_elim
                (tr_tensor_diagonal_loom_charge L (tr_tensor_diagonal_loom_cut_params_base r))
                (tr_tensor_diagonal_socket_charge tr_tensor_diagonal_loom_cut_params_sock r)))
      (\p b. tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_loom_ticket (--(&1)) (p,b)) (\c. &0))
      (\c. F)
      (\r. tr_tensor_diagonal_loom_exp L (tr_tensor_diagonal_loom_cut_params_base r))
      (\r. tr_tensor_diagonal_loom_weight L (tr_tensor_diagonal_loom_cut_params_base r))
      (tr_tensor_diagonal_scale_loom_cap s)
      (tr_tensor_diagonal_loom_cut_params_key P)`;;

let TR_TENSOR_DIAGONAL_LOOM_PID_CP = prove
 (`!s. tr_tensor_diagonal_scale_pid s =
       cartesian_product {i:num | i < tr_tensor_diagonal_scale_L s} (\i. (:bool))`,
  REWRITE_TAC[tr_tensor_diagonal_scale_pid; cartesian_product; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_LOOM_PID_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_pid s)`,
  GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_LOOM_PID_CP; FINITE_CARTESIAN_PRODUCT] THEN
  DISJ2_TAC THEN SIMP_TAC[FINITE_BOOL] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{i:num | i < tr_tensor_diagonal_scale_L s}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_LOOM_ENV_FINITE = prove
 (`!X:A->bool. FINITE X ==> FINITE (tr_tensor_diagonal_env X)`,
  ASM_SMT_TAC[tr_tensor_diagonal_env; FINITE_CROSS; FINITE_CARTESIAN_PRODUCT_FINITE;
    tr_tensor_diagonal_port; FINITE_NUMSEG_LT; tr_tensor_diagonal_dart]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_ALPHABET = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params).
     tr_tensor_diagonal_loom_cut_params s L P
     ==> FINITE (tr_tensor_diagonal_loom_cut_params_alphabet P) /\
         (!a. a IN tr_tensor_diagonal_loom_cut_params_alphabet P
              ==> tr_tensor_diagonal_sep_scheme_key
                    (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep P)) a <
                  tr_tensor_diagonal_scale_meso_names s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_loom_cut_params; tr_tensor_diagonal_meso_scheme;
    tr_tensor_diagonal_sep_scheme; tr_tensor_diagonal_loom_cut_params_alphabet]);;

let TR_TENSOR_DIAGONAL_LOOM_ROW_IN = prove
 (`!(L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) r.
     r IN tr_tensor_diagonal_loom_cut_params_row L P
     ==> tr_tensor_diagonal_loom_cut_params_base r IN tr_tensor_diagonal_loom_R L /\
         tr_tensor_diagonal_loom_cut_params_label r IN tr_tensor_diagonal_loom_cut_params_alphabet P /\
         r IN tr_tensor_diagonal_env (tr_tensor_diagonal_loom_cut_params_color L P) /\
         tr_tensor_diagonal_loom_cut_params_good L P r`,
  ASM_SIMP_TAC[tr_tensor_diagonal_loom_cut_params_row; IN_ELIM_THM; tr_tensor_diagonal_env;
    tr_tensor_diagonal_loom_cut_params_color; IN_CROSS_FST_SND;
    tr_tensor_diagonal_loom_cut_params_base; tr_tensor_diagonal_loom_cut_params_label]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params).
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P
     ==> tr_tensor_diagonal_soup (tr_tensor_diagonal_loom_cut_params_soup s L P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_ALPHABET) THEN
  MP_TAC(ASSUME `tr_tensor_diagonal_loom s (L:(D,R)tr_tensor_diagonal_loom)`) THEN
  REWRITE_TAC[tr_tensor_diagonal_loom] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom)
                  (P:(R,X)tr_tensor_diagonal_loom_cut_params))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_loom_cut_params_color; FINITE_CROSS]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_soup; tr_tensor_diagonal_loom_cut_params_soup; tr_tensor_diagonal_soup_Row;
    tr_tensor_diagonal_soup_Coord; tr_tensor_diagonal_soup_Key; tr_tensor_diagonal_soup_weight;
    tr_tensor_diagonal_soup_key; FINITE_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_row] THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_LOOM_ENV_FINITE];
    ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; tr_tensor_diagonal_loom_receipt; FINITE_CROSS;
      FINITE_BOOL;
      TR_TENSOR_DIAGONAL_LOOM_PID_FINITE; TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART];
    REWRITE_TAC[EMPTY_UNION; IMAGE_EQ_EMPTY; DE_MORGAN_THM] THEN DISJ1_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `(T,(RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F),T))` THEN
    REWRITE_TAC[tr_tensor_diagonal_loom_receipt; IN_CROSS; IN_UNIV; tr_tensor_diagonal_scale_pid; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_ROW_IN];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_ROW_IN; tr_tensor_diagonal_loom_cut_params_key;
      tr_tensor_diagonal_loom_cut_params_label]]);;

(* ------------------------------------------------------------------------- *)
(* Charges.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_LOOM_SUM_MONEY = prove
 (`!(L:(D,R)tr_tensor_diagonal_loom) m.
     tr_tensor_diagonal_multiset (:R) m
     ==> (\c. tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_loom_money L r c)) =
         (\c. tr_tensor_diagonal_misum
                (tr_tensor_diagonal_mmap (tr_tensor_diagonal_loom_label L)
                   (tr_tensor_diagonal_mfilter (tr_tensor_diagonal_loom_mark L) m))
                (\a. tr_tensor_diagonal_loom_ticket (&1) a c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `g:num->R` STRIP_ASSUME_TAC) o
    MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    FINITE_RESTRICT; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB] THEN
  REWRITE_TAC[ISUM_RESTRICT_SET; FUN_EQ_THM] THEN X_GEN_TAC `c:bool#((num->bool)#bool)` THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_loom_money] THEN ASM_SMT_TAC[tr_tensor_diagonal_loom_ticket;
    TR_TENSOR_DIAGONAL_POST_AT_APPLY; COND_ID; INT_NEG_0; INT_ADD_LID]);;

let TR_TENSOR_DIAGONAL_LOOM_SUM_TICKET = prove
 (`!(m:(num->bool)#bool->num) j b a.
     tr_tensor_diagonal_multiset (:(num->bool)#bool) m
     ==> tr_tensor_diagonal_misum m (\a'. tr_tensor_diagonal_loom_ticket j a' (b,a)) =
         &(m a) * (if b then j else --j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `g:num->(num->bool)#bool` STRIP_ASSUME_TAC) o
    MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `isum (Ix:num->bool) (\i. if (g:num->(num->bool)#bool) i = a then (if b then j else --j) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_loom_ticket; TR_TENSOR_DIAGONAL_POST_AT_APPLY; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[GSYM ISUM_RESTRICT_SET; ISUM_CONST; FINITE_RESTRICT]]);;

let TR_TENSOR_DIAGONAL_LOOM_MULTISET_UNIV = prove
 (`!X (m:A->num). tr_tensor_diagonal_multiset X m ==> tr_tensor_diagonal_multiset (:A) m`,
  SIMP_TAC[tr_tensor_diagonal_multiset; SUBSET_UNIV]);;

let TR_TENSOR_DIAGONAL_LOOM_MULTISET_ZERO = prove
 (`!X (m:A->num) x. tr_tensor_diagonal_multiset X m /\ ~(x IN X) ==> m x = 0`,
  REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_LOOM_MMAP_MULTISET = prove
 (`!X Y (f:A->B) m. tr_tensor_diagonal_multiset X m /\ (!x. x IN X ==> f x IN Y)
                   ==> tr_tensor_diagonal_multiset Y (tr_tensor_diagonal_mmap f m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET]);;

let TR_TENSOR_DIAGONAL_LOOM_MFILTER_MULTISET = prove
 (`!X p (m:A->num). tr_tensor_diagonal_multiset X m
                   ==> tr_tensor_diagonal_multiset X (tr_tensor_diagonal_mfilter p m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_msupp; tr_tensor_diagonal_mfilter] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{x:A | ~(m x = 0)}` THEN ASM_REWRITE_TAC[];
    TRANS_TAC SUBSET_TRANS `{x:A | ~(m x = 0)}` THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_LOOM_MONEY_LE_IFF = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) x m.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_R L) m
     ==> ((!c. c IN tr_tensor_diagonal_loom_receipt s
               ==> tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_loom_money L r c) +
                   isum (tr_tensor_diagonal_scale_pid s)
                     (\p. tr_tensor_diagonal_loom_ticket (--(&1)) (p,x p) c) <= &0) <=>
          tr_tensor_diagonal_loom_inputs s L x m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_diagonal_loom s (L:(D,R)tr_tensor_diagonal_loom)`) THEN
  REWRITE_TAC[tr_tensor_diagonal_loom] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_LOOM_SUM_MONEY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_LOOM_MULTISET_UNIV]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!c. isum (tr_tensor_diagonal_scale_pid s)
          (\p. tr_tensor_diagonal_loom_ticket (--(&1)) (p,(x:(num->bool)->bool) p) c) =
        tr_tensor_diagonal_misum
          (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_scale_pid s) (\p. p,x p))
          (\a. tr_tensor_diagonal_loom_ticket (--(&1)) a c)` (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; TR_TENSOR_DIAGONAL_LOOM_PID_FINITE]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_loom_inputs] THEN
  ABBREV_TAC `M1 = tr_tensor_diagonal_mmap (tr_tensor_diagonal_loom_label (L:(D,R)tr_tensor_diagonal_loom))
                     (tr_tensor_diagonal_mfilter (tr_tensor_diagonal_loom_mark L) (m:R->num))` THEN
  ABBREV_TAC `M2 = tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_scale_pid s)
                     (\p. p,(x:(num->bool)->bool) p)` THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_multiset (tr_tensor_diagonal_scale_pid s CROSS (:bool)) (M1:(num->bool)#bool->num) /\
    tr_tensor_diagonal_multiset (tr_tensor_diagonal_scale_pid s CROSS (:bool)) (M2:(num->bool)#bool->num)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["M1"; "M2"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOOM_MMAP_MULTISET THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_MFILTER_MULTISET; IN_CROSS_FST_SND];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN
      SIMP_TAC[TR_TENSOR_DIAGONAL_LOOM_PID_FINITE; IN_CROSS; IN_UNIV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_LOOM_SUM_TICKET;
    TR_TENSOR_DIAGONAL_LOOM_MULTISET_UNIV; tr_tensor_diagonal_loom_receipt; IN_CROSS; IN_UNIV;
    FUN_EQ_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_MULTISET_ZERO; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_LOOM_SOCK_ZERO = prove
 (`!(L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) r k.
     r IN tr_tensor_diagonal_loom_cut_params_row L P /\
     ~(k IN tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P) CROSS
            tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P))
     ==> tr_tensor_diagonal_socket_charge tr_tensor_diagonal_loom_cut_params_sock r k = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_LOOM_ROW_IN) ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_socket_charge] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FST (r:(R#X)#(num->(R#X)#num)) IN tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom)
      (P:(R,X)tr_tensor_diagonal_loom_cut_params) /\
    SND r p IN tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [tr_tensor_diagonal_env]) THEN
    ASM_SIMP_TAC[IN_CROSS_FST_SND; cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_loom_cut_params_sock r p IN
      tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P) CROSS
      tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom)
        (P:(R,X)tr_tensor_diagonal_loom_cut_params)) /\
    tr_tensor_diagonal_swap (tr_tensor_diagonal_loom_cut_params_sock r p) IN
      tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P) CROSS
      tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_sock; tr_tensor_diagonal_env_sock;
      tr_tensor_diagonal_swap; IN_CROSS; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
    UNDISCH_TAC `p IN tr_tensor_diagonal_port` THEN REWRITE_TAC[tr_tensor_diagonal_port; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_pulse; TR_TENSOR_DIAGONAL_POST_AT_APPLY]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID_IFF = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) x m.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_cut_params_row L P) m
     ==> (tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_loom_cut_params_soup s L P) x m <=>
          tr_tensor_diagonal_loom_checks s L x
            (tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base m) /\
          tr_tensor_diagonal_bal tr_tensor_diagonal_loom_cut_params_sock m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `g:num->(R#X)#(num->(R#X)#num)` STRIP_ASSUME_TAC) o
    MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_loom_checks; tr_tensor_diagonal_loom_cut_params_soup;
    tr_tensor_diagonal_soup_Row; tr_tensor_diagonal_soup_Coord; tr_tensor_diagonal_soup_cap;
    tr_tensor_diagonal_soup_exponent; tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_charges;
    tr_tensor_diagonal_soup_charge; tr_tensor_diagonal_soup_ext_charge; tr_tensor_diagonal_soup_threshold] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
               TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB] THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim; ISUM_0; INT_ADD_RID] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_LOOM_ROW_IN;
    TR_TENSOR_DIAGONAL_LOOM_MONEY_LE_IFF; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
    TR_TENSOR_DIAGONAL_SOCKET_CHARGE_LE_IFF; ISUM_EQ_0;
    TR_TENSOR_DIAGONAL_LOOM_SOCK_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Correspondence of configurations.                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_LOOM_SOCK_EQ = prove
 (`tr_tensor_diagonal_loom_cut_params_sock:(R#X)#(num->(R#X)#num)->num->((R#X)#num)#((R#X)#num) =
   tr_tensor_diagonal_env_sock`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_loom_cut_params_sock]);;

let TR_TENSOR_DIAGONAL_LOOM_ENV_UNIV = prove
 (`!(X:A->bool) e. e IN tr_tensor_diagonal_env X ==> e IN tr_tensor_diagonal_env (:A)`,
  ASM_SMT_TAC[tr_tensor_diagonal_env; tr_tensor_diagonal_dart; IN_CROSS_FST_SND;
    IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_FLATTEN_VALID = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) x m.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_loom_cut_params_soup s L P) x m
     ==> tr_tensor_diagonal_loom_valid s L x (tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_cut_params_row
                  (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params))
                  (m:(R#X)#(num->(R#X)#num)->num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_loom_cut_params_soup;
     tr_tensor_diagonal_soup_Row];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID_IFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_loom_valid; tr_tensor_diagonal_loom_weavable] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `g:num->(R#X)#(num->(R#X)#num)` STRIP_ASSUME_TAC) o
    MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC `tr_tensor_diagonal_bal tr_tensor_diagonal_loom_cut_params_sock
                 (tr_tensor_diagonal_multiset_tab (Ix:num->bool) (g:num->(R#X)#(num->(R#X)#num)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BAL_TAB] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:num#num->num#num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`;
    `\i. tr_tensor_diagonal_loom_cut_params_base ((g:num->(R#X)#(num->(R#X)#num)) i)`; `H:num#num->num#num`] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; tr_tensor_diagonal_loom_woven] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_ROW_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ix:num->bool`; `H:num#num->num#num`; `g:num->(R#X)#(num->(R#X)#num)`]
    TR_TENSOR_DIAGONAL_MAP_MATCH_ENV) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_ROW_IN; TR_TENSOR_DIAGONAL_LOOM_ENV_UNIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_LOOM_SOCK_EQ] THEN DISCH_THEN(LABEL_TAC "me") THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom)
      (P:(R,X)tr_tensor_diagonal_loom_cut_params)
      (tr_tensor_diagonal_map_env H (\u. FST ((g:num->(R#X)#(num->(R#X)#num)) u)) v)`
  MP_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_LOOM_ROW_IN]; ALL_TAC] THEN
  SIMP_TAC[tr_tensor_diagonal_loom_cut_params_good; TR_TENSOR_DIAGONAL_MAP_ENV_MAP;
           tr_tensor_diagonal_loom_cut_params_base]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_FACTS = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params).
     tr_tensor_diagonal_loom_cut_params s L P
     ==> tr_tensor_diagonal_sep_scheme (tr_tensor_diagonal_scale_meso_names s) (tr_tensor_diagonal_scale_meso_shrink s)
           (tr_tensor_diagonal_scale_meso_size s)
           (tr_tensor_diagonal_meso_scheme_to_sep_scheme (tr_tensor_diagonal_loom_cut_params_sep P)) /\
         (!r. r IN tr_tensor_diagonal_loom_R L
              ==> tr_tensor_diagonal_loom_cut_params_name P r < tr_tensor_diagonal_scale_meso_names s) /\
         (!r r'. r IN tr_tensor_diagonal_loom_R L /\ r' IN tr_tensor_diagonal_loom_R L /\
                 tr_tensor_diagonal_loom_cut_params_name P r = tr_tensor_diagonal_loom_cut_params_name P r'
                 ==> r = r')`,
  ASM_SMT_TAC[tr_tensor_diagonal_loom_cut_params; tr_tensor_diagonal_meso_scheme]);;

let TR_TENSOR_DIAGONAL_LOOM_ENV_MAP_EQ = prove
 (`!(V:A->bool) G H (L:A->B) v.
     v IN V /\ (!d. d IN tr_tensor_diagonal_dart V ==> H d = G d)
     ==> tr_tensor_diagonal_map_env H L v = tr_tensor_diagonal_map_env G L v`,
  ASM_SIMP_TAC[tr_tensor_diagonal_map_env; PAIR_EQ; RESTRICTION_EXTENSION; tr_tensor_diagonal_port;
    IN_ELIM_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_LIFT_NEAT = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) (V:A->bool) G f x.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> f v IN tr_tensor_diagonal_loom_R L) /\
     tr_tensor_diagonal_loom_neat s L V G f /\
     tr_tensor_diagonal_loom_checks s L x (tr_tensor_diagonal_multiset_tab V f)
     ==> ?r. (!v. v IN V ==> r v IN tr_tensor_diagonal_loom_cut_params_row L P) /\
             tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base (tr_tensor_diagonal_multiset_tab V r) =
             tr_tensor_diagonal_multiset_tab V f /\
             tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_loom_cut_params_soup s L P) x
               (tr_tensor_diagonal_multiset_tab V r) /\
             tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_loom_cut_params_sock r) /\
             tr_tensor_diagonal_cut V G (\v. tr_tensor_diagonal_loom_cut_params_name P (f v))
               (\v. tr_tensor_diagonal_loom_cut_params_key P (r v))
               (tr_tensor_diagonal_scale_meso_shrink s) (tr_tensor_diagonal_scale_meso_size s) /\
             !m. tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_loom_cut_params_soup s L P) x m /\
                 tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base m = tr_tensor_diagonal_multiset_tab V f
                 ==> m = tr_tensor_diagonal_multiset_tab V r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [lm; cp; fv; mp; fr; nt; ck] ->
    (match CONJUNCTS(REWRITE_RULE[tr_tensor_diagonal_loom_neat; tr_tensor_diagonal_loom_woven] nt) with
     [wv; inj; uniq; pc; sp] ->
      (match CONJUNCTS(MATCH_MP TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_FACTS cp) with
       [ss; nlt; ninj] ->
        MAP_EVERY ASSUME_TAC [lm; cp; fv; mp; fr; wv; ck; ss] THEN
        SUBGOAL_THEN `!v. v IN (V:A->bool)
                          ==> tr_tensor_diagonal_loom_cut_params_name (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                                ((f:A->R) v) < tr_tensor_diagonal_scale_meso_names s` ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC nlt THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `!v w. v IN (V:A->bool) /\ w IN V /\
                            tr_tensor_diagonal_loom_cut_params_name (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                              ((f:A->R) v) = tr_tensor_diagonal_loom_cut_params_name P (f w)
                            ==> v = w` ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC inj THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC ninj THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`;
                       `\v. tr_tensor_diagonal_loom_cut_params_name (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                              ((f:A->R) v)`]
          (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_SEP_SCHEME_VALID_ANY) ss)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A->X` (fun cth -> match CONJUNCTS cth with
         [ca; ct; cu] ->
          ASSUME_TAC ca THEN ASSUME_TAC ct THEN
          SUBGOAL_THEN
           `!v. v IN (V:A->bool)
                ==> tr_tensor_diagonal_map_env (G:A#num->A#num) (\u. (f:A->R) u,(c:A->X) u) v IN
                    tr_tensor_diagonal_loom_cut_params_row (L:(D,R)tr_tensor_diagonal_loom)
                      (P:(R,X)tr_tensor_diagonal_loom_cut_params)` ASSUME_TAC THENL
           [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
            REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_row; IN_ELIM_THM; tr_tensor_diagonal_loom_cut_params_good;
                        TR_TENSOR_DIAGONAL_MAP_ENV_MAP; ETA_AX] THEN
            ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_IN; tr_tensor_diagonal_loom_cut_params_color;
              IN_CROSS; tr_tensor_diagonal_loom_cut_params_alphabet];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base
              (tr_tensor_diagonal_multiset_tab (V:A->bool)
                 (tr_tensor_diagonal_map_env (G:A#num->A#num) (\u. (f:A->R) u,(c:A->X) u))) =
            tr_tensor_diagonal_multiset_tab V f` ASSUME_TAC THENL
           [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; tr_tensor_diagonal_loom_cut_params_base;
                         TR_TENSOR_DIAGONAL_MAP_ENV_SELF; ETA_AX];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `tr_tensor_diagonal_map_match (V:A->bool) (G:A#num->A#num)
              (tr_tensor_diagonal_on_ports tr_tensor_diagonal_loom_cut_params_sock
                 (tr_tensor_diagonal_map_env G (\u. (f:A->R) u,(c:A->X) u)))` ASSUME_TAC THENL
           [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_SOCK_EQ; TR_TENSOR_DIAGONAL_MAP_MATCH_ENV_OF];
            ALL_TAC] THEN
          EXISTS_TAC `tr_tensor_diagonal_map_env (G:A#num->A#num) (\u. (f:A->R) u,(c:A->X) u)` THEN
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID_IFF;
              TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_BAL_TAB];
            MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`;
                           `\v. tr_tensor_diagonal_loom_cut_params_name (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                                  ((f:A->R) v)`; `c:A->X`]
             (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_SEP_SCHEME_CUT_ANY) ss)) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
            REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_key; TR_TENSOR_DIAGONAL_MAP_ENV_SELF];
            X_GEN_TAC `m:(R#X)#(num->(R#X)#num)->num` THEN STRIP_TAC THEN
            SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_cut_params_row
                            (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params))
                            (m:(R#X)#(num->(R#X)#num)->num)` ASSUME_TAC THENL
             [ASM_SMT_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_loom_cut_params_soup;
               tr_tensor_diagonal_soup_Row];
              ALL_TAC] THEN
            MP_TAC(ISPECL [`tr_tensor_diagonal_loom_cut_params_row (L:(D,R)tr_tensor_diagonal_loom)
                              (P:(R,X)tr_tensor_diagonal_loom_cut_params)`;
                           `tr_tensor_diagonal_loom_cut_params_base:(R#X)#(num->(R#X)#num)->R`;
                           `m:(R#X)#(num->(R#X)#num)->num`; `V:A->bool`; `f:A->R`]
              TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB_OF_MAP_EQ) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(X_CHOOSE_THEN `g:A->(R#X)#(num->(R#X)#num)` STRIP_ASSUME_TAC) THEN
            FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
            MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `L:(D,R)tr_tensor_diagonal_loom`;
              `P:(R,X)tr_tensor_diagonal_loom_cut_params`; `x:(num->bool)->bool`;
              `tr_tensor_diagonal_multiset_tab (V:A->bool) (g:A->(R#X)#(num->(R#X)#num))`]
              TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID_IFF) THEN
            ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
            UNDISCH_TAC `tr_tensor_diagonal_bal tr_tensor_diagonal_loom_cut_params_sock
                           (tr_tensor_diagonal_multiset_tab (V:A->bool) (g:A->(R#X)#(num->(R#X)#num)))` THEN
            ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BAL_TAB] THEN
            DISCH_THEN(X_CHOOSE_THEN `H:A#num->A#num` STRIP_ASSUME_TAC) THEN
            MP_TAC(ISPECL [`V:A->bool`; `H:A#num->A#num`; `g:A->(R#X)#(num->(R#X)#num)`]
              TR_TENSOR_DIAGONAL_MAP_MATCH_ENV) THEN
            ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_ROW_IN; TR_TENSOR_DIAGONAL_LOOM_ENV_UNIV];
                            ALL_TAC] THEN
            ASM_REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_LOOM_SOCK_EQ] THEN
            DISCH_THEN(fun ge ->
              let bg = ASSUME `!i. i IN (V:A->bool)
                                 ==> tr_tensor_diagonal_loom_cut_params_base ((g:A->(R#X)#(num->(R#X)#num)) i) =
                                     (f:A->R) i` in
              SUBGOAL_THEN `!u. u IN (V:A->bool)
                                ==> FST ((g:A->(R#X)#(num->(R#X)#num)) u) =
                                    ((f:A->R) u,tr_tensor_diagonal_loom_cut_params_label (g u))` ASSUME_TAC THENL
               [ASM_SMT_TAC[tr_tensor_diagonal_loom_cut_params_base;
                 tr_tensor_diagonal_loom_cut_params_label];
                ALL_TAC] THEN
              SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart (V:A->bool) ==> (H:A#num->A#num) d = G d`
                ASSUME_TAC THENL
               [MP_TAC(SPEC `H:A#num->A#num` uniq) THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
                ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
                SUBGOAL_THEN `(g:A->(R#X)#(num->(R#X)#num)) v IN tr_tensor_diagonal_loom_cut_params_row
                                (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params)`
                  (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_LOOM_ROW_IN) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                UNDISCH_TAC `tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom)
                               (P:(R,X)tr_tensor_diagonal_loom_cut_params) ((g:A->(R#X)#(num->(R#X)#num)) v)` THEN
                REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_good] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
                SUBST1_TAC(MP (SPEC `v:A` ge) (ASSUME `(v:A) IN V`)) THEN
                ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_MAP;
                  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR];
                ALL_TAC] THEN
              SUBGOAL_THEN `!v. v IN (V:A->bool)
                                ==> tr_tensor_diagonal_loom_cut_params_label ((g:A->(R#X)#(num->(R#X)#num)) v) =
                                    (c:A->X) v` ASSUME_TAC THENL
               [MP_TAC(SPEC `\v. tr_tensor_diagonal_loom_cut_params_label ((g:A->(R#X)#(num->(R#X)#num)) v)` cu) THEN
                REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
                X_GEN_TAC `v:A` THEN DISCH_TAC THEN
                SUBGOAL_THEN `(g:A->(R#X)#(num->(R#X)#num)) v IN tr_tensor_diagonal_loom_cut_params_row
                                (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params)`
                  (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_LOOM_ROW_IN) THEN ASM_SIMP_TAC[] THENL
                 [ASM_SMT_TAC[tr_tensor_diagonal_loom_cut_params_alphabet];
                  ALL_TAC] THEN
                UNDISCH_TAC `tr_tensor_diagonal_loom_cut_params_good (L:(D,R)tr_tensor_diagonal_loom)
                               (P:(R,X)tr_tensor_diagonal_loom_cut_params) ((g:A->(R#X)#(num->(R#X)#num)) v)` THEN
                REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_good] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
                SUBST1_TAC(MP (SPEC `v:A` ge) (ASSUME `(v:A) IN V`)) THEN
                REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_MAP] THEN
                MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_TERM_TAC THEN
                MATCH_MP_TAC EQ_TRANS THEN
                EXISTS_TAC `tr_tensor_diagonal_map_env (H:A#num->A#num)
                              (\u. tr_tensor_diagonal_loom_cut_params_name (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                                     ((f:A->R) u),
                                   tr_tensor_diagonal_loom_cut_params_label ((g:A->(R#X)#(num->(R#X)#num)) u)) v` THEN
                ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR;
                  TR_TENSOR_DIAGONAL_LOOM_ENV_MAP_EQ];
                ALL_TAC] THEN
              MATCH_MP_TAC TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
              FIRST_ASSUM(SUBST1_TAC o MATCH_MP ge) THEN
              TRANS_TAC EQ_TRANS `tr_tensor_diagonal_map_env (G:A#num->A#num)
                                    (\u. FST ((g:A->(R#X)#(num->(R#X)#num)) u)) v` THEN
              CONJ_TAC THENL
               [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_ENV_MAP_EQ];
                ALL_TAC] THEN
              MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR THEN
              EXISTS_TAC `V:A->bool` THEN
              ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[])]
         | _ -> failwith "lift4"))
       | _ -> failwith "lift3")
     | _ -> failwith "lift2")
   | _ -> failwith "lift1"));;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_BIJECTIVE_FLATTEN = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) x.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     tr_tensor_diagonal_loom_regular s L
     ==> BIJ (tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base)
           (tr_tensor_diagonal_soup_config s (tr_tensor_diagonal_loom_cut_params_soup s L P) x)
           (tr_tensor_diagonal_loom_config s L x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; tr_tensor_diagonal_soup_config; tr_tensor_diagonal_loom_config; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_loom_regular; TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_LIFT_NEAT;
    tr_tensor_diagonal_loom_valid; TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_FLATTEN_VALID]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VAL = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) x.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     tr_tensor_diagonal_loom_regular s L
     ==> tr_tensor_diagonal_soup_val s (tr_tensor_diagonal_loom_cut_params_soup s L P) x =
         tr_tensor_diagonal_loom_val s L x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_BIJECTIVE_FLATTEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_val; tr_tensor_diagonal_loom_val] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_loom_config s (L:(D,R)tr_tensor_diagonal_loom) x =
    IMAGE (tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base)
      (tr_tensor_diagonal_soup_config s (tr_tensor_diagonal_loom_cut_params_soup s L
        (P:(R,X)tr_tensor_diagonal_loom_cut_params)) x)` SUBST1_TAC THENL
   [ASM_SMT_TAC[BIJ; SURJ; IN_IMAGE]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `m:(R#X)#(num->(R#X)#num)->num` THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_config; IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_cut_params_row
                  (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params))
                  (m:(R#X)#(num->(R#X)#num)->num)` MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_loom_cut_params_soup;
     tr_tensor_diagonal_soup_Row];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; tr_tensor_diagonal_soup_term;
    tr_tensor_diagonal_loom_term;
    tr_tensor_diagonal_soup_exponent; tr_tensor_diagonal_soup_weights;
      tr_tensor_diagonal_loom_cut_params_soup;
    tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_weight;
      TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB]);;

(* ------------------------------------------------------------------------- *)
(* Sparsity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_LOOM_SUM_KEY_LOAD_LE = prove
 (`!(m:Y->num) (Ks:K->bool) (key:Y->K) (q:Y->C->int).
     tr_tensor_diagonal_multiset (:Y) m /\ FINITE Ks /\
     (!y. ~(m y = 0) ==> key y IN Ks) /\ (!y. FINITE {c | ~(q y c = &0)})
     ==> nsum Ks (\k. tr_tensor_diagonal_load
                        (\c. tr_tensor_diagonal_misum (tr_tensor_diagonal_mfilter (\y. key y = k) m) (\y. q y c))) <=
         tr_tensor_diagonal_mnsum m (\y. tr_tensor_diagonal_load (q y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `g:num->Y` STRIP_ASSUME_TAC) o
    MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `!i. i IN Ix ==> (key:Y->K) ((g:num->Y) i) IN Ks` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`Ix:num->bool`; `g:num->Y`; `(g:num->Y) i`] TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB; FINITE_RESTRICT] THEN
  TRANS_TAC LE_TRANS
   `nsum (Ks:K->bool) (\k. nsum {i | i IN Ix /\ (key:Y->K) ((g:num->Y) i) = k}
                            (\i. tr_tensor_diagonal_load ((q:Y->C->int) (g i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{i | i IN Ix /\ (key:Y->K) ((g:num->Y) i) = k}`; `\i. (q:Y->C->int) ((g:num->Y) i)`]
      TR_TENSOR_DIAGONAL_LOAD_FINSET_SUM_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    ASM_SIMP_TAC[NSUM_GROUP; SUBSET; FORALL_IN_IMAGE; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_LOOM_PID_CARD = prove
 (`!s. CARD (tr_tensor_diagonal_scale_pid s) = tr_tensor_diagonal_scale_N s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_PID_CP; TR_TENSOR_DIAGONAL_MAP_CARD_CP; FINITE_NUMSEG_LT;
    FINITE_BOOL; CARD_BOOL; NPRODUCT_CONST; CARD_NUMSEG_LT; tr_tensor_diagonal_scale_N]);;

let TR_TENSOR_DIAGONAL_LOOM_POST_AT_FINITE = prove
 (`!(k:C) z. FINITE {c | ~(tr_tensor_diagonal_post_at k z c = &0)}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:C}` THEN
  ASM_SMT_TAC[FINITE_SING; TR_TENSOR_DIAGONAL_POST_AT_APPLY]);;

let TR_TENSOR_DIAGONAL_LOOM_MONEY_LOAD = prove
 (`!(L:(D,R)tr_tensor_diagonal_loom) r.
     tr_tensor_diagonal_load (tr_tensor_diagonal_loom_money L r) <=
     (if tr_tensor_diagonal_loom_mark L r then 2 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_loom_money; tr_tensor_diagonal_loom_ticket] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOAD_ADD_LE; TR_TENSOR_DIAGONAL_LOOM_POST_AT_FINITE;
     TR_TENSOR_DIAGONAL_LOAD_POST_AT_LE];
    REWRITE_TAC[INT_NEG_0; TR_TENSOR_DIAGONAL_POST_AT_ZERO; INT_ADD_LID; TR_TENSOR_DIAGONAL_LOAD_ZERO; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_LOOM_MONEY_SPARSE = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) x m.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_R L) m /\
     tr_tensor_diagonal_loom_inputs s L x m
     ==> tr_tensor_diagonal_mnsum m (\r. tr_tensor_diagonal_load (tr_tensor_diagonal_loom_money L r)) <=
         tr_tensor_diagonal_scale_N s * 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_loom_inputs s (L:(D,R)tr_tensor_diagonal_loom) x m` THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_loom_R (L:(D,R)tr_tensor_diagonal_loom)) (m:R->num)` THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `g:num->R` STRIP_ASSUME_TAC) o
    MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_loom_inputs; TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; FINITE_RESTRICT; TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB] THEN
  DISCH_THEN(MP_TAC o AP_TERM `tr_tensor_diagonal_mcard:((num->bool)#bool->num)->num`) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB; FINITE_RESTRICT; TR_TENSOR_DIAGONAL_LOOM_PID_FINITE;
               TR_TENSOR_DIAGONAL_LOOM_PID_CARD] THEN
  DISCH_TAC THEN
  TRANS_TAC LE_TRANS `nsum Ix (\i. if tr_tensor_diagonal_loom_mark (L:(D,R)tr_tensor_diagonal_loom) ((g:num->R) i)
                                   then 2 else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_LOOM_MONEY_LOAD];
    ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_LOOM_MONEY_FINITE = prove
 (`!(L:(D,R)tr_tensor_diagonal_loom) r. FINITE {c | ~(tr_tensor_diagonal_loom_money L r c = &0)}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(T,tr_tensor_diagonal_loom_label (L:(D,R)tr_tensor_diagonal_loom) r),
               (F,tr_tensor_diagonal_loom_label L r)}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
              tr_tensor_diagonal_loom_money; tr_tensor_diagonal_loom_ticket; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_LOOM_KEY_LT = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) r.
     tr_tensor_diagonal_loom_cut_params s L P /\ r IN tr_tensor_diagonal_loom_cut_params_row L P
     ==> tr_tensor_diagonal_loom_cut_params_key P r < tr_tensor_diagonal_scale_meso_names s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_ALPHABET; TR_TENSOR_DIAGONAL_LOOM_ROW_IN;
    tr_tensor_diagonal_loom_cut_params_key; tr_tensor_diagonal_loom_cut_params_label]);;

let TR_TENSOR_DIAGONAL_LOOM_SOCK_FINITE = prove
 (`!(L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) r.
     FINITE (tr_tensor_diagonal_loom_cut_params_color L P) /\ r IN tr_tensor_diagonal_loom_cut_params_row L P
     ==> FINITE {z | ~(tr_tensor_diagonal_socket_charge tr_tensor_diagonal_loom_cut_params_sock r z = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom)
                (P:(R,X)tr_tensor_diagonal_loom_cut_params)) CROSS
              tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P)` THEN
  ASM_SMT_TAC[FINITE_CROSS; TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART;
    TR_TENSOR_DIAGONAL_LOOM_SOCK_ZERO]);;

let TR_TENSOR_DIAGONAL_LOOM_CARD_UNION3_LE = prove
 (`!(s:A->bool) t u. FINITE s /\ FINITE t /\ FINITE u
     ==> CARD (s UNION (t UNION u)) <= CARD s + CARD t + CARD u`,
  ASM_SMT_TAC[CARD_UNION_LE; FINITE_UNION]);;

let TR_TENSOR_DIAGONAL_LOOM_COORD_CARD_LE = prove
 (`!(A:A->bool) (B:B->bool) (C:C->bool) (Q:A+(B+C)->int).
     FINITE {a | ~(Q (INL a) = &0)} /\ FINITE B /\ FINITE {z | ~(Q (INR (INR z)) = &0)}
     ==> CARD {c | c IN IMAGE INL A UNION IMAGE INR (IMAGE INL B UNION IMAGE INR C) /\ ~(Q c = &0)} <=
         tr_tensor_diagonal_load (\a. Q (INL a)) + CARD B + tr_tensor_diagonal_load (\z. Q (INR (INR z)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_load] THEN
  TRANS_TAC LE_TRANS
   `CARD ((IMAGE INL {a | ~((Q:A+(B+C)->int) (INL a) = &0)} UNION
           (IMAGE INR (IMAGE INL (B:B->bool)) UNION IMAGE INR (IMAGE INR {z | ~(Q (INR (INR z)) = &0)}))):
          A+(B+C)->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; SUBSET; IN_ELIM_THM;
      IMP_CONJ; FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; injectivity "sum"; GSYM(distinctness "sum");
      UNWIND_THM1] THEN MESON_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_CARD_UNION3_LE; FINITE_IMAGE; CARD_IMAGE_INJ]]);;

let TR_TENSOR_DIAGONAL_LOOM_SPARSITY_LE = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) (V:A->bool) G r x.
     tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G /\
     (!v. v IN V ==> r v IN tr_tensor_diagonal_loom_cut_params_row L P) /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_loom_cut_params_sock r) /\
     tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_loom_cut_params_soup s L P) x
       (tr_tensor_diagonal_multiset_tab V r)
     ==> tr_tensor_diagonal_soup_sparsity (tr_tensor_diagonal_loom_cut_params_soup s L P)
           (tr_tensor_diagonal_multiset_tab V r) <=
         (tr_tensor_diagonal_map_cross V G (\v. tr_tensor_diagonal_loom_cut_params_key P (r v)) + 1) *
         (1 + CARD (tr_tensor_diagonal_loom_D L)) +
         (tr_tensor_diagonal_scale_N s * 2 +
          tr_tensor_diagonal_map_cross V G (\v. tr_tensor_diagonal_loom_cut_params_key P (r v)) * 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_diagonal_loom s (L:(D,R)tr_tensor_diagonal_loom)`) THEN
  REWRITE_TAC[tr_tensor_diagonal_loom] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom)
                  (P:(R,X)tr_tensor_diagonal_loom_cut_params))` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_loom_cut_params_color; FINITE_CROSS;
     TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_ALPHABET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN (V:A->bool)
                    ==> tr_tensor_diagonal_loom_cut_params_key (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                          ((r:A->(R#X)#(num->(R#X)#num)) v) < tr_tensor_diagonal_scale_meso_names s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_KEY_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `L:(D,R)tr_tensor_diagonal_loom`;
    `P:(R,X)tr_tensor_diagonal_loom_cut_params`; `x:(num->bool)->bool`;
    `tr_tensor_diagonal_multiset_tab (V:A->bool) (r:A->(R#X)#(num->(R#X)#num))`]
    TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SOUP_VALID_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; tr_tensor_diagonal_loom_checks] THEN
  STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_sparsity; tr_tensor_diagonal_loom_cut_params_soup; tr_tensor_diagonal_soup_Key;
    tr_tensor_diagonal_soup_group; tr_tensor_diagonal_soup_key; tr_tensor_diagonal_soup_Coord;
    tr_tensor_diagonal_soup_charges; tr_tensor_diagonal_soup_charge] THEN
  TRANS_TAC LE_TRANS
   `nsum {k | k < tr_tensor_diagonal_scale_meso_names s}
      (\k. (if k IN IMAGE (\v. tr_tensor_diagonal_loom_cut_params_key (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                                 ((r:A->(R#X)#(num->(R#X)#num)) v)) V
            then 1 + CARD (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)) else 0) +
           tr_tensor_diagonal_load
             (\c. tr_tensor_diagonal_misum
                    (tr_tensor_diagonal_mfilter (\y. tr_tensor_diagonal_loom_cut_params_key P y = k)
                       (tr_tensor_diagonal_multiset_tab (V:A->bool) r))
                    (\y. tr_tensor_diagonal_loom_money L (tr_tensor_diagonal_loom_cut_params_base y) c)) +
           tr_tensor_diagonal_load
             (\a. tr_tensor_diagonal_misum
                    (tr_tensor_diagonal_mfilter (\y. tr_tensor_diagonal_loom_cut_params_key P y = k)
                       (tr_tensor_diagonal_multiset_tab V r))
                    (\y. tr_tensor_diagonal_socket_charge tr_tensor_diagonal_loom_cut_params_sock y a)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k IN IMAGE (\v. tr_tensor_diagonal_loom_cut_params_key (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                                     ((r:A->(R#X)#(num->(R#X)#num)) v)) (V:A->bool)` THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`tr_tensor_diagonal_loom_receipt s`; `tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)`;
                     `tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color (L:(D,R)tr_tensor_diagonal_loom)
                         (P:(R,X)tr_tensor_diagonal_loom_cut_params)) CROSS
                      tr_tensor_diagonal_dart (tr_tensor_diagonal_loom_cut_params_color L P)`;
                     `\c:bool#((num->bool)#bool)+(D+(((R#X)#num)#((R#X)#num))).
                         tr_tensor_diagonal_misum
                            (tr_tensor_diagonal_mfilter (\y. tr_tensor_diagonal_loom_cut_params_key
                                 (P:(R,X)tr_tensor_diagonal_loom_cut_params) y = k)
                               (tr_tensor_diagonal_multiset_tab (V:A->bool) (r:A->(R#X)#(num->(R#X)#num))))
                            (\y. tr_tensor_diagonal_sum_elim
                                   (tr_tensor_diagonal_loom_money (L:(D,R)tr_tensor_diagonal_loom)
                                      (tr_tensor_diagonal_loom_cut_params_base y))
                                   (tr_tensor_diagonal_sum_elim
                                      (tr_tensor_diagonal_loom_charge L (tr_tensor_diagonal_loom_cut_params_base y))
                                      (tr_tensor_diagonal_socket_charge tr_tensor_diagonal_loom_cut_params_sock y)) c)`]
        TR_TENSOR_DIAGONAL_LOOM_COORD_CARD_LE) THEN
      REWRITE_TAC[tr_tensor_diagonal_sum_elim] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
          FINITE_RESTRICT] THEN CONJ_TAC THEN
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_SFAST_FINITE_SUPPORT_SUM THEN
        ASM_SIMP_TAC[FINITE_RESTRICT; TR_TENSOR_DIAGONAL_LOOM_MONEY_FINITE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_SOCK_FINITE];
        ASM_SMT_TAC[]];
      SUBGOAL_THEN
       `tr_tensor_diagonal_mfilter (\y. tr_tensor_diagonal_loom_cut_params_key
                                      (P:(R,X)tr_tensor_diagonal_loom_cut_params) y = k)
          (tr_tensor_diagonal_multiset_tab (V:A->bool) (r:A->(R#X)#(num->(R#X)#num))) =
        tr_tensor_diagonal_mempty` (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB] THEN
        SUBGOAL_THEN `{i | i IN (V:A->bool) /\
                           tr_tensor_diagonal_loom_cut_params_key (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                             ((r:A->(R#X)#(num->(R#X)#num)) i) = k} = {}` SUBST1_TAC THENL
         [ASM_SMT_TAC[IN_IMAGE];
          REWRITE_TAC[FUN_EQ_THM; TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB; tr_tensor_diagonal_mempty;
                      NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES]];
        REWRITE_TAC[tr_tensor_diagonal_misum; tr_tensor_diagonal_msupp; tr_tensor_diagonal_mempty;
                    EMPTY_GSPEC; ISUM_CLAUSES; CARD_CLAUSES] THEN ARITH_TAC]];
    SIMP_TAC[NSUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= a' /\ b <= b' /\ c <= c' ==> a + b + c <= a' + b' + c'`) THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_SMT_TAC[CARD_SUBSET; FINITE_IMAGE;
        TR_TENSOR_DIAGONAL_MAP_CARD_RANGE_LE_CROSS_ADD_ONE];
      TRANS_TAC LE_TRANS
       `tr_tensor_diagonal_mnsum
          (tr_tensor_diagonal_multiset_tab (V:A->bool) (r:A->(R#X)#(num->(R#X)#num)))
          (\y. tr_tensor_diagonal_load
                 (tr_tensor_diagonal_loom_money (L:(D,R)tr_tensor_diagonal_loom)
                    (tr_tensor_diagonal_loom_cut_params_base y)))` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_LOOM_SUM_KEY_LOAD_LE o
          lhand o snd) THEN
        REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_LOOM_MONEY_FINITE; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN ASM_REWRITE_TAC[IN_UNIV];
          ALL_TAC] THEN
        X_GEN_TAC `y:(R#X)#(num->(R#X)#num)` THEN
        MP_TAC(ISPECL [`V:A->bool`; `r:A->(R#X)#(num->(R#X)#num)`; `y:(R#X)#(num->(R#X)#num)`]
          TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB) THEN
        ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
        STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_MONEY_SPARSE; TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB]];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SOCKET_CHARGE_SPARSE; FINITE_NUMSEG_LT; IN_ELIM_THM;
       tr_tensor_diagonal_map_cross]]]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SPARSE_RESULT = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params) x m.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     tr_tensor_diagonal_loom_regular s L /\ CARD (tr_tensor_diagonal_loom_D L) <= tr_tensor_diagonal_scale_B s 1 /\
     tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_loom_cut_params_soup s L P) x m
     ==> tr_tensor_diagonal_soup_sparsity (tr_tensor_diagonal_loom_cut_params_soup s L P) m <=
         tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap) /\
         !k. tr_tensor_diagonal_mcard (tr_tensor_diagonal_soup_group (tr_tensor_diagonal_loom_cut_params_soup s L P) m k) <=
             tr_tensor_diagonal_scale_meso_size s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_loom_valid s (L:(D,R)tr_tensor_diagonal_loom) x
                  (tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base (m:(R#X)#(num->(R#X)#num)->num))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_FLATTEN_VALID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:(num->bool)->bool`;
                `tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base (m:(R#X)#(num->(R#X)#num)->num)`]
    (REWRITE_RULE[tr_tensor_diagonal_loom_regular]
      (ASSUME `tr_tensor_diagonal_loom_regular s (L:(D,R)tr_tensor_diagonal_loom)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->R` (X_CHOOSE_THEN `G:num#num->num#num`
    STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `L:(D,R)tr_tensor_diagonal_loom`;
    `P:(R,X)tr_tensor_diagonal_loom_cut_params`; `V:num->bool`; `G:num#num->num#num`; `f:num->R`;
    `x:(num->bool)->bool`] TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_LIFT_NEAT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_loom_valid];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->(R#X)#(num->(R#X)#num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(m:(R#X)#(num->(R#X)#num)->num) =
                tr_tensor_diagonal_multiset_tab (V:num->bool) (r:num->(R#X)#(num->(R#X)#num))` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab (V:num->bool) (f:num->R) =
               tr_tensor_diagonal_mmap tr_tensor_diagonal_loom_cut_params_base
                 (tr_tensor_diagonal_multiset_tab V (r:num->(R#X)#(num->(R#X)#num)))` THEN
  DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC
   `X = tr_tensor_diagonal_map_cross (V:num->bool) (G:num#num->num#num)
          (\v. tr_tensor_diagonal_loom_cut_params_key (P:(R,X)tr_tensor_diagonal_loom_cut_params)
                 ((r:num->(R#X)#(num->(R#X)#num)) v))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `CARD (V:num->bool) <= tr_tensor_diagonal_scale_loom_cap s` ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_loom_valid; tr_tensor_diagonal_loom_checks;
       TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `X <= tr_tensor_diagonal_scale_N s *
           tr_tensor_diagonal_scale_B s
             (tr_tensor_diagonal_peak - (3 * tr_tensor_diagonal_gap) DIV 2)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `tr_tensor_diagonal_scale_meso_shrink s * X <=
        tr_tensor_diagonal_scale_meso_shrink s *
        (tr_tensor_diagonal_scale_N s *
         tr_tensor_diagonal_scale_B s
           (tr_tensor_diagonal_peak - (3 * tr_tensor_diagonal_gap) DIV 2))`
      MP_TAC THENL
       [TRANS_TAC LE_TRANS `CARD (V:num->bool) + tr_tensor_diagonal_scale_meso_size s *
                              (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_L s)` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[tr_tensor_diagonal_cut; tr_tensor_diagonal_loom_neat];
          DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
            [ASSUME `CARD (V:num->bool) <= tr_tensor_diagonal_scale_loom_cap s`;
             tr_tensor_diagonal_scale_meso_shrink; tr_tensor_diagonal_scale_meso_size;
             tr_tensor_diagonal_scale_loom_cap] []];
        ASM_SMT_TAC[LE_MULT_LCANCEL; tr_tensor_diagonal_scale_meso_shrink;
          TR_TENSOR_DIAGONAL_SCALE_B_POS]];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS
     `(X + 1) * (1 + CARD (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom))) +
      (tr_tensor_diagonal_scale_N s * 2 + X * 2)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "X" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOOM_SPARSITY_LE THEN
      EXISTS_TAC `x:(num->bool)->bool` THEN ASM_SMT_TAC[tr_tensor_diagonal_loom_neat];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `X <= tr_tensor_diagonal_scale_N s *
                      tr_tensor_diagonal_scale_B s
                        (tr_tensor_diagonal_peak - (3 * tr_tensor_diagonal_gap) DIV 2)`;
         ASSUME `CARD (tr_tensor_diagonal_loom_D (L:(D,R)tr_tensor_diagonal_loom)) <= tr_tensor_diagonal_scale_B s 1`]
        []];
    X_GEN_TAC `k:num` THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_group; tr_tensor_diagonal_loom_cut_params_soup; tr_tensor_diagonal_soup_key;
                TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB; FINITE_RESTRICT] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_diagonal_cut]) THEN SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SMALL_A = prove
 (`!s (L:(D,R)tr_tensor_diagonal_loom) (P:(R,X)tr_tensor_diagonal_loom_cut_params).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_loom s L /\ tr_tensor_diagonal_loom_cut_params s L P /\
     tr_tensor_diagonal_loom_regular s L /\ CARD (tr_tensor_diagonal_loom_D L) <= tr_tensor_diagonal_scale_B s 1
     ==> tr_tensor_diagonal_soup_small_a s (tr_tensor_diagonal_loom_cut_params_soup s L P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_soup_small_a] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_loom_cut_params_soup; tr_tensor_diagonal_soup_cap;
                tr_tensor_diagonal_scale_loom_cap; LE_REFL];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SPARSE_RESULT];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_LOOM_CUT_PARAMS_SPARSE_RESULT) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_scale_meso_size]]);;

