(* ========================================================================= *)
(* The view of a sector on its degree word is an actual layout, one word     *)
(* leg per row and per tap (RH_GRADED_VIEW_WORD_LAYOUT,                      *)
(* RH_GRADED_SECTOR_VIEW_EQ).                                                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_defs.ml).                                 *)
(*  - The words of one axis (rh_graded_word (+) n k, k:num) have the codes   *)
(*    rh_graded_num_word_codes n k, a word u coded by                        *)
(*    rh_graded_num_word_code n u = ixfun (i < n) (Ixn o u).                 *)
(*  - The word layout rh_graded_word_layout a n d is the product of the pi   *)
(*    layouts of atoms over the rows and over the taps, pulled back          *)
(*    (tr_tensor_layout_comap) along the coded equivalence                   *)
(*    rh_graded_word_axes Xs Is n (a word code to the pair of the codes of   *)
(*    its axes).                                                             *)
(*  - The view of a layout L is tr_tensor_layout_view L; in                  *)
(*    RH_GRADED_VIEW_WORD_LAYOUT the map on codes is the identity. The       *)
(*    theorems assume finitely many rows and taps and d a degree of the      *)
(*    array (FINITE (rh_graded_x a), FINITE (rh_graded_i a),                 *)
(*    d IN rh_graded_degrees a).                                             *)
(*  - RH_GRADED_WORD_LAYOUT_FMT: the format of the layout.                   *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let rh_graded_num_word_code = new_definition
 `rh_graded_num_word_code (n:num) (u:num->num) =
    ixfun {i | i < n} (\i. Ixn (u i))`;;

let rh_graded_num_word_codes = new_definition
 `rh_graded_num_word_codes (n:num) (k:num) =
    IMAGE (rh_graded_num_word_code n) (rh_graded_word (+) n k)`;;

let rh_graded_word_axes = new_definition
 `rh_graded_word_axes (Xs:idx->bool) (Is:idx->bool) (n:num) (c:idx) =
    ixpair
      (ixfun Xs (\x. rh_graded_num_word_code n
                       (\i. FST (rh_graded_word_decode Xs Is n c i) x)))
      (ixfun Is (\j. rh_graded_num_word_code n
                       (\i. SND (rh_graded_word_decode Xs Is n c i) j)))`;;

let rh_graded_word_layout = new_definition
 `rh_graded_word_layout (a:(A)rh_graded) (n:num) (d:(idx->num)#(idx->num)) =
    tr_tensor_layout_comap
      (rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d)
      (tr_tensor_layout_prod
         (tr_tensor_layout_pi (rh_graded_x a)
            (\x. tr_tensor_layout_atom (rh_graded_row a x)
                   (rh_graded_num_word_codes n (FST d x))))
         (tr_tensor_layout_pi (rh_graded_i a)
            (\j. tr_tensor_layout_atom (rh_graded_tap a j)
                   (rh_graded_num_word_codes n (SND d j)))))
      (rh_graded_word_axes (rh_graded_x a) (rh_graded_i a) n)`;;

let RH_GRADED_WORD_DEG_COMPONENTS = prove
 (`!n d (w:num->(idx->num)#(idx->num)).
        w IN rh_graded_word rh_graded_deg_add n d <=>
        (!x. (\i. FST (w i) x) IN rh_graded_word (+) n (FST d x)) /\
        (!j. (\i. SND (w i) j) IN rh_graded_word (+) n (SND d j))`,
  ASM_SIMP_TAC[RH_GRADED_DEG_ADD_MONOIDAL; RH_GRADED_WORD_PROD; RH_GRADED_FUN_OP_MONOIDAL;
    MONOIDAL_ADD; RH_GRADED_WORD_FUN; o_DEF]);;

let RH_GRADED_NUM_WORD_CODE_INJ = prove
 (`!n u v. rh_graded_num_word_code n u = rh_graded_num_word_code n v <=>
           !i. i < n ==> u i = v i`,
  SIMP_TAC[rh_graded_num_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT;
           IN_ELIM_THM; TR_BASIC_IDX_INJ]);;

let RH_GRADED_WORD_AXES_CODE = prove
 (`!(Xs:idx->bool) (Is:idx->bool) n d w.
        FINITE Xs /\ FINITE Is /\ d IN rh_graded_degs Xs Is /\
        w IN rh_graded_word rh_graded_deg_add n d
        ==> rh_graded_word_axes Xs Is n (rh_graded_word_code Xs Is n w) =
            ixpair (ixfun Xs (\x. rh_graded_num_word_code n (\i. FST (w i) x)))
                   (ixfun Is (\j. rh_graded_num_word_code n (\i. SND (w i) j)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_graded_word_axes; RH_GRADED_WORD_CODE]);;

let RH_GRADED_ZERO_NUM_WORD = prove
 (`!n. (\i:num. 0) IN rh_graded_word (+) n 0`,
  REWRITE_TAC[RH_GRADED_WORD_NUM; IN_ELIM_THM; NSUM_0]);;

let RH_GRADED_WORD_AXES_BIJ = prove
 (`!(Xs:idx->bool) (Is:idx->bool) n d.
        FINITE Xs /\ FINITE Is /\ d IN rh_graded_degs Xs Is
        ==> BIJ (rh_graded_word_axes Xs Is n) (rh_graded_word_codes Xs Is n d)
              (ixprod (ixpi Xs (\x. rh_graded_num_word_codes n (FST d x)))
                      (ixpi Is (\j. rh_graded_num_word_codes n (SND d j))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; rh_graded_word_codes; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!w. w IN rh_graded_word rh_graded_deg_add n d
        ==> rh_graded_word_axes Xs Is n (rh_graded_word_code Xs Is n w) IN
            ixprod (ixpi Xs (\x. rh_graded_num_word_codes n (FST d x)))
                   (ixpi Is (\j. rh_graded_num_word_codes n (SND d j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_GRADED_WORD_AXES_CODE; TR_BASIC_IXPAIR_IN_IXPROD;
                 TR_BASIC_IXFUN_IN_IXPI] THEN
    ASM_SMT_TAC[rh_graded_num_word_codes; RH_GRADED_WORD_DEG_COMPONENTS; FUN_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:num->(idx->num)#(idx->num)` THEN DISCH_TAC THEN
    X_GEN_TAC `w':num->(idx->num)#(idx->num)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_GRADED_WORD_AXES_CODE; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ;
                 RH_GRADED_NUM_WORD_CODE_INJ] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RH_GRADED_WORD_EXT THEN
    MAP_EVERY EXISTS_TAC
     [`rh_graded_deg_add:(idx->num)#(idx->num)->(idx->num)#(idx->num)->(idx->num)#(idx->num)`;
      `n:num`; `d:(idx->num)#(idx->num)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(w:num->(idx->num)#(idx->num)) i IN rh_graded_degs Xs Is /\
      (w':num->(idx->num)#(idx->num)) i IN rh_graded_degs Xs Is`
    MP_TAC THENL
     [CONJ_TAC THEN ASM_SIMP_TAC[RH_GRADED_WORD_LETTER_LEMMA];
      ALL_TAC] THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_SMT_TAC[PAIR_EQ; FUN_EQ_THM];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN
  REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXPI; rh_graded_num_word_codes;
              IN_IMAGE; EXISTS_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:idx` (X_CHOOSE_THEN `B:idx` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?U. !x. x IN Xs ==> g x = rh_graded_num_word_code n (U x) /\
                        U x IN rh_graded_word (+) n (FST (d:(idx->num)#(idx->num)) x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?V. !j. j IN Is ==> g' j = rh_graded_num_word_code n (V j) /\
                        V j IN rh_graded_word (+) n (SND (d:(idx->num)#(idx->num)) j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `w = \i:num. ((\x. if x IN Xs then (U:idx->num->num) x i else 0),
                 (\j. if j IN Is then (V:idx->num->num) j i else 0))` THEN
  SUBGOAL_THEN `w IN rh_graded_word rh_graded_deg_add n (d:(idx->num)#(idx->num))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[RH_GRADED_WORD_DEG_COMPONENTS] THEN
    UNDISCH_TAC `(d:(idx->num)#(idx->num)) IN rh_graded_degs Xs Is` THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN ASM_SMT_TAC[ETA_AX;
      RH_GRADED_ZERO_NUM_WORD];
    ALL_TAC] THEN
  EXISTS_TAC `w:num->(idx->num)#(idx->num)` THEN
  ASM_SIMP_TAC[RH_GRADED_WORD_AXES_CODE; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ] THEN
  EXPAND_TAC "w" THEN ASM_SIMP_TAC[RH_GRADED_NUM_WORD_CODE_INJ]);;

let RH_GRADED_FINITE_NUM_WORD_CODES = prove
 (`!n k. FINITE (rh_graded_num_word_codes n k)`,
  SIMP_TAC[rh_graded_num_word_codes; FINITE_IMAGE; RH_GRADED_WORD_FINITE_NUM]);;

let RH_GRADED_WORD_PRODUCT_FMT = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a)
        ==> tr_tensor_layout_fmt
              (tr_tensor_layout_prod
                 (tr_tensor_layout_pi (rh_graded_x a)
                    (\x. tr_tensor_layout_atom (rh_graded_row a x)
                           (rh_graded_num_word_codes n (FST d x))))
                 (tr_tensor_layout_pi (rh_graded_i a)
                    (\j. tr_tensor_layout_atom (rh_graded_tap a j)
                           (rh_graded_num_word_codes n (SND d j))))) =
            ixprod (ixpi (rh_graded_x a) (\x. rh_graded_num_word_codes n (FST d x)))
                   (ixpi (rh_graded_i a) (\j. rh_graded_num_word_codes n (SND d j)))`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI;
           TR_TENSOR_LAYOUT_REL_ATOM; RH_GRADED_FINITE_NUM_WORD_CODES]);;

let RH_GRADED_COMAP_LAYOUT_FMT = prove
 (`!Y (L:(S)layout) e.
        BIJ e Y (tr_tensor_layout_fmt L)
        ==> tr_tensor_layout_fmt (tr_tensor_layout_comap Y L e) = Y`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_COMAP]);;

let RH_GRADED_WORD_LAYOUT_BIJ = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> BIJ (rh_graded_word_axes (rh_graded_x a) (rh_graded_i a) n)
              (rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d)
              (tr_tensor_layout_fmt
                (tr_tensor_layout_prod
                   (tr_tensor_layout_pi (rh_graded_x a)
                      (\x. tr_tensor_layout_atom (rh_graded_row a x)
                             (rh_graded_num_word_codes n (FST d x))))
                   (tr_tensor_layout_pi (rh_graded_i a)
                      (\j. tr_tensor_layout_atom (rh_graded_tap a j)
                             (rh_graded_num_word_codes n (SND d j))))))`,
  ASM_SMT_TAC[RH_GRADED_WORD_PRODUCT_FMT; RH_GRADED_WORD_AXES_BIJ; rh_graded_degrees]);;

let RH_GRADED_WORD_LAYOUT_FMT = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> tr_tensor_layout_fmt (rh_graded_word_layout a n d) =
            rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d`,
  ASM_SMT_TAC[rh_graded_word_layout; RH_GRADED_COMAP_LAYOUT_FMT; RH_GRADED_WORD_LAYOUT_BIJ]);;

let RH_GRADED_VIEW_WORD_LAYOUT = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> tr_tensor_layout_view (rh_graded_word_layout a n d) =
            rh_view_comap
              (rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d)
              (rh_view_pow (rh_graded_degree_view a) n) (\c. c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_VIEW_EXT; TR_TENSOR_LAYOUT_REL_VIEW; RH_VIEW_REL_COMAP] THEN
  MAP_EVERY X_GEN_TAC [`s:real^2`; `c:idx`; `c':idx`] THEN
  REWRITE_TAC[rh_graded_word_layout] THEN
  MP_TAC(SPEC_ALL RH_GRADED_WORD_LAYOUT_BIJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_LAYOUT_REL_COMAP th]) THEN
  ASM_CASES_TAC
   `c IN rh_graded_word_codes (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n d /\
    c' IN rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d`
  THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `c IN ixpow (rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded))) n /\
    c' IN ixpow (rh_view_carrier (rh_graded_degree_view a)) n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_CODES_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_POW] THEN
  UNDISCH_TAC `c IN rh_graded_word_codes (rh_graded_x (a:(A)rh_graded))
                  (rh_graded_i a) n d` THEN
  UNDISCH_TAC `c' IN rh_graded_word_codes (rh_graded_x (a:(A)rh_graded))
                   (rh_graded_i a) n d` THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d IN rh_graded_degs (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a)`
  ASSUME_TAC THENL [ASM_MESON_TAC[rh_graded_degrees]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_GRADED_WORD_AXES_CODE; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
               TR_TENSOR_LAYOUT_REL_PI_FUN; TR_TENSOR_LAYOUT_REL_ATOM;
               RH_GRADED_FINITE_NUM_WORD_CODES] THEN
  SUBGOAL_THEN
   `!u:num->(idx->num)#(idx->num).
       u IN rh_graded_word rh_graded_deg_add n d
       ==> (!x. rh_graded_num_word_code n (\i. FST (u i) x) IN
                rh_graded_num_word_codes n (FST d x)) /\
           (!j. rh_graded_num_word_code n (\i. SND (u i) j) IN
                rh_graded_num_word_codes n (SND d j)) /\
           (!i. u i IN rh_graded_degrees (a:(A)rh_graded))`
  (fun th -> MP_TAC(SPEC `w:num->(idx->num)#(idx->num)` th) THEN
             MP_TAC(SPEC `w':num->(idx->num)#(idx->num)` th)) THENL
   [ASM_SMT_TAC[rh_graded_num_word_codes; RH_GRADED_WORD_DEG_COMPONENTS; FUN_IN_IMAGE;
     rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_GRADED_NUM_WORD_CODE_INJ; rh_graded_word_code; TR_BASIC_IXAPP_IXFUN;
    FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_graded_code; RH_GRADED_DEGREE_VIEW_REL; rh_graded_deg_rel]);;

let RH_GRADED_SECTOR_VIEW_EQ = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> rh_graded_sector_view a n d =
            rh_view_prod (rh_view_pow (rh_view_center (rh_graded_label a)) n)
                         (tr_tensor_layout_view (rh_graded_word_layout a n d))`,
  ASM_SMT_TAC[RH_GRADED_VIEW_WORD_LAYOUT; rh_graded_sector_view]);;
