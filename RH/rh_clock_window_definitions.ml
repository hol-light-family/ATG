(* ========================================================================= *)
(* Factorization algorithm and template terms of the clock window: the       *)
(* speed sides and cuts, the Newton iteration for the two inverse factors    *)
(* rh_clock_window_fast and rh_clock_window_slow, the window series, the     *)
(* slot insertion rh_clock_window_insert_window, the terms of the            *)
(* correction template with their evaluation and degree bounds, and the      *)
(* template assertion rh_clock_window_has_template.                          *)
(*                                                                           *)
(* Encoding. Series and multisets are those of                               *)
(* RH/rh_clock_window_series.ml, matrices, letters, masks and the            *)
(* criterion those of RH/rh_clock_formula_expr.ml and                        *)
(* RH/rh_clock_window_api.ml. For an sring r:R sring and a cell set          *)
(* c:C->bool, the matrices form the sring rh_clock_matrix_sring r c and      *)
(* the series over them the sring                                            *)
(* rh_clock_window_series (rh_clock_matrix_sring r c), whose sring           *)
(* operations (sring_mul, sring_sub, sring_1) are used in the definitions;   *)
(* the polarized exponential of the letter assignment is                     *)
(* rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT and the        *)
(* constant series of L is rh_clock_window_series_const. The letter          *)
(* assignment is TT:A->C->C->R (TT since T is a HOL constant).               *)
(*  - The speed sides are the type rh_clock_window_side (constructors        *)
(*    _fast, _slow), with the condition rh_clock_window_side_allows.         *)
(*  - The cut is rh_clock_window_cut r c side t u n, a function on series;   *)
(*    its additivity is RH_CLOCK_WINDOW_CUT_ADDITIVE.                        *)
(*  - The Newton iteration is rh_clock_window_iterate r c t u TT n (a pair   *)
(*    of series, by primitive recursion); the inverse factors, the window    *)
(*    series, the mark and the slot insertion are rh_clock_window_fast,      *)
(*    _slow, _window, _mark, _insert_window.                                 *)
(*  - A term is an element of the record type rh_clock_window_term           *)
(*    (constructor rh_clock_window_term_mk, accessors _slots, _pad, _high,   *)
(*    _extra) with the validity predicate rh_clock_window_term B e (slots a  *)
(*    finite multiset of letters of rh_clock_letters B, pad < B). Its        *)
(*    evaluation and its bounds are rh_clock_window_term_eval and _bounds;   *)
(*    the sum of f over a multiset s is the nsum over the support of s of    *)
(*    s l times f l.                                                         *)
(*  - rh_clock_window_has_template is meant for all rings R; as              *)
(*    rh_clock_is_correction in RH/rh_clock_formula_api.ml it is             *)
(*    polymorphic in R with a phantom argument:                              *)
(*    rh_clock_window_has_template c t B a b m k (:R). The finite set s of   *)
(*    terms is valid, the integer multiple cf e times a matrix is            *)
(*    rh_clock_matrix_smul r c (sring_of_int r (cf e)), the sum over s is    *)
(*    sring_sum in the matrix sring.                                         *)
(*  - Coefficient identities are stated at multisets                         *)
(*    (rh_clock_window_multiset), and assume FINITE c and series in the      *)
(*    carrier where the ring laws are used;                                  *)
(*    RH_CLOCK_WINDOW_COEFF_ITERATE_EMPTY assumes FINITE c.                  *)
(*    rh_clock_window_has_template asks the criterion for letter matrices    *)
(*    TT over c on the alphabet rh_clock_letters B.                          *)
(*                                                                           *)
(* Priority: prioritize_real (times and speeds); naturals are typed.         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_window_series.ml";;
needs "RH/rh_clock_window_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Speed sides and cuts.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_side_INDUCT,rh_clock_window_side_RECURSION = define_type
 "rh_clock_window_side = rh_clock_window_side_fast | rh_clock_window_side_slow";;

let rh_clock_window_side_allows = define
 `(rh_clock_window_side_allows rh_clock_window_side_fast (u:real) (n:num)
                               (d:real) <=> &n * u <= d) /\
  (rh_clock_window_side_allows rh_clock_window_side_slow u n d <=>
     d < &n * u)`;;

let rh_clock_window_cut = new_definition
 `rh_clock_window_cut (r:R sring) (c:C->bool) (side:rh_clock_window_side)
                      (t:C->real) (u:real) (n:num) (f:(A->num)->C->C->R) =
        rh_clock_window_series_of_coeff
          (\s. rh_clock_mask r c
                 (\i j. rh_clock_window_side_allows side u
                          (rh_clock_window_mset_card s + n) (t i - t j))
                 (rh_clock_window_series_coeff s f))`;;

let RH_CLOCK_WINDOW_COEFF_CUT = prove
 (`!(r:R sring) (c:C->bool) side t u n (f:(A->num)->C->C->R) s.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_cut r c side t u n f) =
            rh_clock_mask r c
              (\i j. rh_clock_window_side_allows side u
                       (rh_clock_window_mset_card s + n) (t i - t j))
              (rh_clock_window_series_coeff s f)`,
  SIMP_TAC[rh_clock_window_cut; RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF]);;

let RH_CLOCK_WINDOW_DEF_MASK_NEG = prove
 (`!(r:R sring) (c:C->bool) P M.
        rh_clock_mask r c P (rh_clock_matrix_neg r c M) =
        rh_clock_matrix_neg r c (rh_clock_mask r c P M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:C`; `j:C`] THEN
  REWRITE_TAC[rh_clock_mask; rh_clock_matrix_neg; RESTRICTION; COND_RATOR] THEN
  ASM_SMT_TAC[SRING_NEG_0]);;

let RH_CLOCK_WINDOW_CUT_ADDITIVE = prove
 (`!(r:R sring) (c:C->bool) side t u n.
        FINITE c
        ==> (!f:(A->num)->C->C->R.
                f IN sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))
                ==> rh_clock_window_cut r c side t u n f IN
                    sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))) /\
            rh_clock_window_cut r c side t u n
              (sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c))) =
            (sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c))
             :(A->num)->C->C->R) /\
            (!f g:(A->num)->C->C->R.
                f IN sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
                g IN sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))
                ==> rh_clock_window_cut r c side t u n
                      (sring_add
                         (rh_clock_window_series (rh_clock_matrix_sring r c))
                         f g) =
                    sring_add
                      (rh_clock_window_series (rh_clock_matrix_sring r c))
                      (rh_clock_window_cut r c side t u n f)
                      (rh_clock_window_cut r c side t u n g)) /\
            (!f:(A->num)->C->C->R.
                f IN sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))
                ==> rh_clock_window_cut r c side t u n
                      (sring_neg
                         (rh_clock_window_series (rh_clock_matrix_sring r c))
                         f) =
                    sring_neg
                      (rh_clock_window_series (rh_clock_matrix_sring r c))
                      (rh_clock_window_cut r c side t u n f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_carrier; IN_ELIM_THM;
    RH_CLOCK_MATRIX_SRING; rh_clock_window_cut; rh_clock_window_series_of_coeff;
    rh_clock_window_series_coeff; RH_CLOCK_MASK; rh_clock_window_series_zero;
      RH_CLOCK_MASK_ZERO; rh_clock_window_series_add;
    RH_CLOCK_MASK_ADD; rh_clock_window_series_neg; RH_CLOCK_WINDOW_DEF_MASK_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The Newton iteration and the inverse factors.                             *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_iterate = define
 `(rh_clock_window_iterate (r:R sring) (c:C->bool) (t:C->real) (u:real)
                           (TT:A->C->C->R) 0 =
     (sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c)),
      sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c)))) /\
  (rh_clock_window_iterate r c t u TT (SUC n) =
     let ss = rh_clock_window_series (rh_clock_matrix_sring r c) in
     let v = rh_clock_window_iterate r c t u TT n in
     let err = sring_sub ss
                 (sring_mul ss
                    (sring_mul ss (FST v)
                       (rh_clock_window_series_expo
                          (rh_clock_matrix_sring r c) TT))
                    (SND v))
                 (sring_1 ss) in
     (sring_mul ss
        (sring_sub ss (sring_1 ss)
           (rh_clock_window_cut r c rh_clock_window_side_fast t u 0 err))
        (FST v),
      sring_mul ss (SND v)
        (sring_sub ss (sring_1 ss)
           (rh_clock_window_cut r c rh_clock_window_side_slow t u 0 err))))`;;

let RH_CLOCK_WINDOW_DEF_LE_EMPTY = prove
 (`{t:A->num | rh_clock_window_mset_le t rh_clock_window_mset_empty} =
   {rh_clock_window_mset_empty}`,
  GEN_REWRITE_TAC I [EXTENSION] THEN ASM_SIMP_TAC[IN_ELIM_THM; IN_SING;
    rh_clock_window_mset_le; rh_clock_window_mset_empty; FUN_EQ_THM; LE]);;

let RH_CLOCK_WINDOW_DEF_COEFF_MUL_EMPTY = prove
 (`!(rr:R sring) (f:(A->num)->R) g.
        rh_clock_window_series_coeff rh_clock_window_mset_empty f IN
        sring_carrier rr /\
        rh_clock_window_series_coeff rh_clock_window_mset_empty g IN
        sring_carrier rr
        ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
              (sring_mul (rh_clock_window_series rr) f g) =
            sring_mul rr
              (rh_clock_window_series_coeff rh_clock_window_mset_empty f)
              (rh_clock_window_series_coeff rh_clock_window_mset_empty g)`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RH_CLOCK_WINDOW_SERIES;
    RH_CLOCK_WINDOW_SERIES_COEFF_MUL; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_DEF_LE_EMPTY; SRING_SUM_SING] THEN
  SUBGOAL_THEN `rh_clock_window_mset_choose rh_clock_window_mset_empty
                  (rh_clock_window_mset_empty:A->num) = 1 /\
                rh_clock_window_mset_sub rh_clock_window_mset_empty
                  (rh_clock_window_mset_empty:A->num) = rh_clock_window_mset_empty`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[rh_clock_window_mset_choose; rh_clock_window_mset_sub;
                rh_clock_window_mset_empty; SUB_REFL; EMPTY_GSPEC;
                NPRODUCT_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SRING_OF_NUM_1; SRING_MUL_LID; SRING_MUL]);;

let RH_CLOCK_WINDOW_DEF_COEFF_SUB = prove
 (`!(rr:R sring) (f:(A->num)->R) g s.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s
              (sring_sub (rh_clock_window_series rr) f g) =
            sring_sub rr (rh_clock_window_series_coeff s f)
                         (rh_clock_window_series_coeff s g)`,
  SIMP_TAC[sring_sub; RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_add;
           rh_clock_window_series_neg; rh_clock_window_series_coeff]);;

let RH_CLOCK_WINDOW_DEF_MASK_SRING_0 = prove
 (`!(r:R sring) (c:C->bool) P.
        FINITE c
        ==> rh_clock_mask r c P (sring_0 (rh_clock_matrix_sring r c)) =
            sring_0 (rh_clock_matrix_sring r c)`,
  SIMP_TAC[RH_CLOCK_MATRIX_SRING; RH_CLOCK_MASK_ZERO]);;

let RH_CLOCK_WINDOW_DEF_COEFF_SRING_ONE = prove
 (`!rr:R sring.
        rh_clock_window_series_coeff (rh_clock_window_mset_empty:A->num)
          (sring_1 (rh_clock_window_series rr)) = sring_1 rr`,
  REWRITE_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_COEFF_ONE_EMPTY]);;

let RH_CLOCK_WINDOW_DEF_ITERATE_EMPTY = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) n.
        FINITE c
        ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
              (FST(rh_clock_window_iterate r c t u TT n)) =
            sring_1 (rh_clock_matrix_sring r c) /\
            rh_clock_window_series_coeff rh_clock_window_mset_empty
              (SND(rh_clock_window_iterate r c t u TT n)) =
            sring_1 (rh_clock_matrix_sring r c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[rh_clock_window_iterate] THENL
   [REWRITE_TAC[RH_CLOCK_WINDOW_DEF_COEFF_SRING_ONE]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_DEF_COEFF_MUL_EMPTY; RH_CLOCK_WINDOW_DEF_COEFF_SUB;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_COEFF_CUT;
    RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY; SRING_1; SRING_MUL_LID;
    SRING_SUB_REFL; SRING_SUB_RZERO; RH_CLOCK_WINDOW_DEF_MASK_SRING_0;
    RH_CLOCK_WINDOW_DEF_COEFF_SRING_ONE]);;

let RH_CLOCK_WINDOW_COEFF_ITERATE_EMPTY = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) n.
        FINITE c
        ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
              (FST(rh_clock_window_iterate r c t u TT n)) =
            rh_clock_matrix_one r c /\
            rh_clock_window_series_coeff rh_clock_window_mset_empty
              (SND(rh_clock_window_iterate r c t u TT n)) =
            rh_clock_matrix_one r c`,
  SIMP_TAC[RH_CLOCK_WINDOW_DEF_ITERATE_EMPTY; RH_CLOCK_MATRIX_SRING]);;

let rh_clock_window_fast = new_definition
 `rh_clock_window_fast (r:R sring) (c:C->bool) (t:C->real) (u:real)
                       (TT:A->C->C->R) =
        rh_clock_window_series_of_coeff
          (\s. rh_clock_window_series_coeff s
                 (FST(rh_clock_window_iterate r c t u TT
                        (rh_clock_window_mset_card s))))`;;

let rh_clock_window_slow = new_definition
 `rh_clock_window_slow (r:R sring) (c:C->bool) (t:C->real) (u:real)
                       (TT:A->C->C->R) =
        rh_clock_window_series_of_coeff
          (\s. rh_clock_window_series_coeff s
                 (SND(rh_clock_window_iterate r c t u TT
                        (rh_clock_window_mset_card s))))`;;

(* ------------------------------------------------------------------------- *)
(* The window series and the slot insertion.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_window = new_definition
 `rh_clock_window_window (r:R sring) (c:C->bool) (t:C->real) (a:real) (b:real)
                         (TT:A->C->C->R) =
        sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (rh_clock_window_fast r c t a TT)
             (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))
          (rh_clock_window_slow r c t b TT)`;;

let rh_clock_window_mark = new_definition
 `rh_clock_window_mark (r:R sring) (c:C->bool) (t:C->real) (u:real)
                       (TT:A->C->C->R) (L:C->C->R) =
        rh_clock_window_cut r c rh_clock_window_side_fast t u 1
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                   (rh_clock_window_fast r c t u TT)
                   (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))
                (rh_clock_window_series_const (rh_clock_matrix_sring r c) L))
             (rh_clock_window_slow r c t u TT))`;;

let rh_clock_window_insert_window = new_definition
 `rh_clock_window_insert_window (r:R sring) (c:C->bool) (t:C->real)
                                (a:real) (b:real) (TT:A->C->C->R) (x:A) =
        let L = rh_clock_mask r c (\i j. a <= t i - t j) (TT x) in
        sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (rh_clock_window_window r c t a b TT)
             (rh_clock_window_mark r c t b TT L))
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (rh_clock_window_mark r c t a TT L)
             (rh_clock_window_window r c t a b TT))`;;

(* ------------------------------------------------------------------------- *)
(* Terms of the correction template.                                         *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_term_INDUCT,rh_clock_window_term_RECURSION = define_type
 "rh_clock_window_term =
    rh_clock_window_term_mk (rh_clock_letter->num) num num bool";;

let rh_clock_window_term_slots = define
 `rh_clock_window_term_slots (rh_clock_window_term_mk sl pd hi ex) = sl`;;

let rh_clock_window_term_pad = define
 `rh_clock_window_term_pad (rh_clock_window_term_mk sl pd hi ex) = pd`;;

let rh_clock_window_term_high = define
 `rh_clock_window_term_high (rh_clock_window_term_mk sl pd hi ex) = hi`;;

let rh_clock_window_term_extra = define
 `rh_clock_window_term_extra (rh_clock_window_term_mk sl pd hi ex) = ex`;;

let rh_clock_window_term = new_definition
 `rh_clock_window_term (B:num) (e:rh_clock_window_term) <=>
        rh_clock_window_multiset (rh_clock_window_term_slots e) /\
        (!l. ~(rh_clock_window_term_slots e l = 0) ==> l IN rh_clock_letters B) /\
        rh_clock_window_term_pad e < B`;;

let RH_CLOCK_WINDOW_TERM_EXT = prove
 (`!e e'. e = e' <=>
          rh_clock_window_term_slots e = rh_clock_window_term_slots e' /\
          rh_clock_window_term_pad e = rh_clock_window_term_pad e' /\
          rh_clock_window_term_high e = rh_clock_window_term_high e' /\
          (rh_clock_window_term_extra e <=> rh_clock_window_term_extra e')`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `e:rh_clock_window_term`
    (prove_cases_thm rh_clock_window_term_INDUCT)) THEN
  MP_TAC(SPEC `e':rh_clock_window_term`
    (prove_cases_thm rh_clock_window_term_INDUCT)) THEN
  ASM_SMT_TAC[rh_clock_window_term_slots; rh_clock_window_term_pad;
    rh_clock_window_term_high; rh_clock_window_term_extra]);;

let rh_clock_window_term_eval = new_definition
 `rh_clock_window_term_eval (r:R sring) (c:C->bool) (t:C->real) (a:real)
                            (b:real) (TT:rh_clock_letter->C->C->R)
                            (e:rh_clock_window_term) =
        rh_clock_matrix_mul r c
          (rh_clock_matrix_mul r c
             (rh_clock_window_series_coeff (rh_clock_window_term_slots e)
                (rh_clock_window_insert_window r c t a b TT
                   (rh_clock_letter_pad (rh_clock_window_term_pad e))))
             (rh_clock_window_series_coeff
                (rh_clock_window_mset_replicate (rh_clock_window_term_high e)
                                                rh_clock_letter_bit)
                (rh_clock_window_fast r c t b TT)))
          (if rh_clock_window_term_extra e then TT rh_clock_letter_bit
           else rh_clock_matrix_one r c)`;;

let rh_clock_window_term_bounds = new_definition
 `rh_clock_window_term_bounds (B:num) (m:num) (k:num) (e:rh_clock_window_term) <=>
        rh_clock_window_mset_card (rh_clock_window_term_slots e) + 1 +
        rh_clock_window_term_high e + 1 <= 2 * k /\
        nsum {l | ~(rh_clock_window_term_slots e l = 0)}
             (\l. rh_clock_window_term_slots e l * rh_clock_letter_scaled l) + 1 =
        2 * m * B /\
        nsum {l | ~(rh_clock_window_term_slots e l = 0)}
             (\l. rh_clock_window_term_slots e l * rh_clock_letter_cost l) <=
        2 * m * B - m`;;

(* ------------------------------------------------------------------------- *)
(* The correction-template assertion.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_has_template = new_definition
 `rh_clock_window_has_template (c:C->bool) (t:C->real) (B:num) (a:real)
                               (b:real) (m:num) (k:num) (rty:R->bool) <=>
        ?s cf.
          FINITE s /\ (!e. e IN s ==> rh_clock_window_term B e) /\
          CARD s <= (2 * k + 1) EXP (2 * B + 4) /\
          (!e. e IN s ==> rh_clock_window_term_bounds B m k e) /\
          (!e. num_of_int(abs(cf e:int)) <= 2 EXP (12 * k)) /\
          (!(r:R sring) TT.
              (!l. l IN rh_clock_letters B ==> TT l IN rh_clock_matrix r c)
              ==> rh_clock_criterion r c t a b m k B TT
                    (sring_sum (rh_clock_matrix_sring r c) s
                       (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e))
                              (rh_clock_window_term_eval r c t a b TT e))))`;;
