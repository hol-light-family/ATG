(* ========================================================================= *)
(* The representability calculus for packed data (all coefficients of a      *)
(* series up to degree 2k): constants, the exponential, differences,         *)
(* products (two rounds: distinct terms and binomial multiplicities), cuts,  *)
(* the correction step, the Newton iteration of the clock window, the        *)
(* inverse factors fast and slow, and the pad insertion                      *)
(* (RH_CLOCK_FORMULA_PACKED_CONST, _EXPO, _SUB, _MUL, _CUT, _CORRECT,        *)
(* _NEWTON, _FACTORS, _INSERT).                                              *)
(*                                                                           *)
(* Encoding. Setups, charges, inputs and representability are those of       *)
(* RH/rh_clock_formula_rep.ml: a setup is p:rh_clock_params, c:C->bool,      *)
(* t:C->real with rh_clock_formula_setup p c t; that x is represented is     *)
(* rh_clock_formula_rep p c t n ch x; the charges are the record type        *)
(* rh_clock_formula_charge with _mk, _deg, _zero, _add. Series, cuts, the    *)
(* iteration, the factors and the pad insertion (rh_clock_window_series,     *)
(* rh_clock_window_cut, rh_clock_window_iterate, rh_clock_window_fast,       *)
(* rh_clock_window_slow, rh_clock_window_insert_window):                     *)
(* RH/rh_clock_window_series.ml, RH/rh_clock_window_definitions.ml,          *)
(* RH/rh_clock_window_newton.ml.                                             *)
(*  - The charge of a multiset s of letters is the constant                  *)
(*    rh_clock_formula_charge s (same name as the record type, which HOL     *)
(*    allows): degree the size of s, low and scaled the sums over the        *)
(*    support of s of s l times the letter cost and scaled values, force F.  *)
(*  - A family (a series for every input) is a function                      *)
(*    f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R *)
(*    with the ring type R a type variable, as for the values x of           *)
(*    rh_clock_formula_rep. Its values matter only at inputs                 *)
(*    (rh_clock_formula_input p c r TT).                                     *)
(*  - That f is packed is rh_clock_formula_packed p c t n ch f: for every    *)
(*    multiset s of letters of the alphabet (support in rh_clock_letters     *)
(*    (rh_clock_params_big_b p)) of size at most 2 k, the coefficient        *)
(*    family is represented with charge ch + charge s.                       *)
(*  - f - g, f * g, 1 on families are the series sring operations of         *)
(*    rh_clock_window_series (rh_clock_matrix_sring r c), pointwise in the   *)
(*    input; constants, the exponential, cuts and the iteration are as in    *)
(*    the window files, at the times t of the setup; a, b are                *)
(*    rh_clock_params_a p and rh_clock_params_b p; the index j of a pad is   *)
(*    a j < rh_clock_params_big_b p.                                         *)
(* The lemmas that conclude rh_clock_formula_packed assume                   *)
(* rh_clock_formula_setup p c t, except RH_CLOCK_FORMULA_PACKED_MONO;        *)
(* RH_CLOCK_FORMULA_PACKED_CORRECT assumes the constant coefficient for      *)
(* inputs.                                                                   *)
(*                                                                           *)
(* Priority: prioritize_num (budgets); reals and ring elements are typed.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_rep.ml";;
needs "RH/rh_clock_window_definitions.ml";;
needs "RH/rh_clock_window_counting.ml";;
needs "RH/rh_clock_window_newton.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Charges of multisets of slots.                                            *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_charge = new_definition
 `rh_clock_formula_charge (s:rh_clock_letter->num) =
    rh_clock_formula_charge_mk (rh_clock_window_mset_card s)
      (nsum {l | ~(s l = 0)} (\l. s l * rh_clock_letter_cost l))
      (nsum {l | ~(s l = 0)} (\l. s l * rh_clock_letter_scaled l))
      F`;;

let RH_CLOCK_FORMULA_PACKED_NSUM_ADD = prove
 (`!(s:A->num) t f g.
        FINITE {x | ~(s x = 0)} /\ FINITE {x | ~(t x = 0)} /\
        (!x. s x = 0 ==> f x = 0) /\ (!x. t x = 0 ==> g x = 0)
        ==> nsum {x | ~(s x + t x = 0)} (\x. f x + g x) =
            nsum {x | ~(s x = 0)} f + nsum {x | ~(t x = 0)} g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:A | ~(s x + t x = 0)} =
                {x | ~(s x = 0)} UNION {x | ~(t x = 0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; FINITE_UNION] THEN BINOP_TAC THEN
  ASM_SMT_TAC[NSUM_SUPERSET]);;

let RH_CLOCK_FORMULA_CHARGE_DEG = prove
 (`!s:rh_clock_letter->num.
        rh_clock_formula_charge_deg (rh_clock_formula_charge s) =
        rh_clock_window_mset_card s`,
  REWRITE_TAC[rh_clock_formula_charge; rh_clock_formula_charge_deg]);;

let RH_CLOCK_FORMULA_CHARGE_ZERO_EMPTY = prove
 (`rh_clock_formula_charge rh_clock_window_mset_empty =
   rh_clock_formula_charge_zero`,
  REWRITE_TAC[rh_clock_formula_charge; rh_clock_formula_charge_zero;
              rh_clock_window_mset_card; rh_clock_window_mset_empty;
              EMPTY_GSPEC; NSUM_CLAUSES]);;

let RH_CLOCK_FORMULA_CHARGE_ADD_MSET = prove
 (`!s t:rh_clock_letter->num.
        rh_clock_window_multiset s /\ rh_clock_window_multiset t
        ==> rh_clock_formula_charge (\x. s x + t x) =
            rh_clock_formula_charge_add (rh_clock_formula_charge s)
                                        (rh_clock_formula_charge t)`,
  ASM_SIMP_TAC[rh_clock_window_multiset; rh_clock_formula_charge; rh_clock_formula_charge_add;
    rh_clock_formula_charge_deg; rh_clock_formula_charge_low; rh_clock_formula_charge_scaled;
    rh_clock_formula_charge_force; rh_clock_window_mset_card; RIGHT_ADD_DISTRIB;
    RH_CLOCK_FORMULA_PACKED_NSUM_ADD; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Packed families.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_packed = new_definition
 `rh_clock_formula_packed (p:rh_clock_params) (c:C->bool) (t:C->real)
      (n:num) (ch:rh_clock_formula_charge)
      (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R)
      <=>
    !s. rh_clock_window_multiset s /\
        (!l. ~(s l = 0) ==> l IN rh_clock_letters (rh_clock_params_big_b p)) /\
        rh_clock_window_mset_card s <= 2 * rh_clock_params_k p
        ==> rh_clock_formula_rep p c t n
              (rh_clock_formula_charge_add ch (rh_clock_formula_charge s))
              (\r TT. rh_clock_window_series_coeff s (f r TT))`;;

let RH_CLOCK_FORMULA_PACKED_CHARGE_ID = prove
 (`(!x. rh_clock_formula_charge_add rh_clock_formula_charge_zero x = x) /\
   (!x. rh_clock_formula_charge_add x rh_clock_formula_charge_zero = x)`,
  MESON_TAC[RH_CLOCK_FORMULA_CHARGE_ADD_MONOID]);;

let RH_CLOCK_FORMULA_PACKED_SETUP_FINITE = prove
 (`!p (c:C->bool) t. rh_clock_formula_setup p c t ==> FINITE c`,
  SIMP_TAC[rh_clock_formula_setup]);;

let RH_CLOCK_FORMULA_PACKED_CARD_POS = prove
 (`!s:A->num. rh_clock_window_multiset s /\ ~(s = rh_clock_window_mset_empty)
              ==> 0 < rh_clock_window_mset_card s`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~(s = rh_clock_window_mset_empty:A->num)` THEN
  REWRITE_TAC[FUN_EQ_THM; rh_clock_window_mset_empty; NOT_FORALL_THM] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_COUNT_LE_CARD]);;

let RH_CLOCK_FORMULA_PACKED_MONO = prove
 (`!p (c:C->bool) t n n' ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R).
        rh_clock_formula_packed p c t n ch f /\ n <= n'
        ==> rh_clock_formula_packed p c t n' ch f`,
  ASM_SMT_TAC[rh_clock_formula_packed; RH_CLOCK_FORMULA_REP_MONO]);;

let RH_CLOCK_FORMULA_PACKED_CONST = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_formula_setup p c t /\ rh_clock_formula_rep p c t n ch x
        ==> rh_clock_formula_packed p c t n ch
              (\r TT. rh_clock_window_series_const (rh_clock_matrix_sring r c)
                        (x r TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  REWRITE_TAC[rh_clock_formula_packed] THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_CONST] THEN
  ASM_CASES_TAC `s = rh_clock_window_mset_empty:rh_clock_letter->num` THEN
  ASM_SIMP_TAC[RH_CLOCK_FORMULA_CHARGE_ZERO_EMPTY; RH_CLOCK_FORMULA_PACKED_CHARGE_ID; ETA_AX;
    RH_CLOCK_MATRIX_SRING; RH_CLOCK_FORMULA_REP_ZERO]);;

let RH_CLOCK_FORMULA_PACKED_ONE = prove
 (`!p (c:C->bool) t n.
        rh_clock_formula_setup p c t
        ==> rh_clock_formula_packed p c t n rh_clock_formula_charge_zero
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  sring_1
                    (rh_clock_window_series (rh_clock_matrix_sring r c)))`,
  ASM_SIMP_TAC[RH_CLOCK_FORMULA_PACKED_SETUP_FINITE; RH_CLOCK_WINDOW_SERIES;
    rh_clock_window_series_one; RH_CLOCK_FORMULA_PACKED_CONST; RH_CLOCK_MATRIX_SRING;
    RH_CLOCK_FORMULA_REP_ONE]);;

let RH_CLOCK_FORMULA_PACKED_CHARGE_SING = prove
 (`!a:rh_clock_letter.
        rh_clock_formula_charge (\x. if a = x then 1 else 0) =
        rh_clock_formula_charge_mk 1 (rh_clock_letter_cost a)
                                     (rh_clock_letter_scaled a) F`,
  GEN_TAC THEN REWRITE_TAC[rh_clock_formula_charge; rh_clock_window_mset_card] THEN
  SUBGOAL_THEN `{x:rh_clock_letter | ~((if a = x then 1 else 0) = 0)} = {a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[ARITH_RULE `~(1 = 0)`];
    REWRITE_TAC[NSUM_SING; MULT_CLAUSES]]);;

let RH_CLOCK_FORMULA_PACKED_EXPO_LIST = prove
 (`!p (c:C->bool) t l.
        rh_clock_formula_setup p c t /\
        (!x. MEM x l ==> x IN rh_clock_letters (rh_clock_params_big_b p))
        ==> rh_clock_formula_rep p c t 1
              (rh_clock_formula_charge (rh_clock_window_mset_of_list l))
              (\(r:R sring) TT. ITLIST (rh_clock_matrix_mul r c) (MAP TT l)
                                       (rh_clock_matrix_one r c))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MAP; ITLIST] THEN
    SUBGOAL_THEN `rh_clock_window_mset_of_list ([]:rh_clock_letter list) =
                  rh_clock_window_mset_empty` SUBST1_TAC THENL
     [REWRITE_TAC[rh_clock_window_mset_of_list; rh_clock_window_mset_empty;
                  FILTER; LENGTH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_CHARGE_ZERO_EMPTY; RH_CLOCK_FORMULA_REP_ONE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:rh_clock_letter`; `l:rh_clock_letter list`] THEN
  REWRITE_TAC[MEM] THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_mset_of_list (CONS (a:rh_clock_letter) l) =
    (\x. (if a = x then 1 else 0) + rh_clock_window_mset_of_list l x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_mset_of_list; FILTER; LENGTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_formula_charge
      (\x. (if (a:rh_clock_letter) = x then 1 else 0) +
           rh_clock_window_mset_of_list l x) =
    rh_clock_formula_charge_add
      (rh_clock_formula_charge_mk 1 (rh_clock_letter_cost a)
                                    (rh_clock_letter_scaled a) F)
      (rh_clock_formula_charge (rh_clock_window_mset_of_list l))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RH_CLOCK_FORMULA_PACKED_CHARGE_SING] THEN
    MP_TAC(ISPECL [`\x:rh_clock_letter. if a = x then 1 else 0`;
                   `rh_clock_window_mset_of_list (l:rh_clock_letter list)`]
      RH_CLOCK_FORMULA_CHARGE_ADD_MSET) THEN
    REWRITE_TAC[RH_CLOCK_WINDOW_MSET_OF_LIST] THEN ANTS_TAC THENL
     [REWRITE_TAC[rh_clock_window_multiset] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:rh_clock_letter}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      MESON_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MAP; ITLIST; RH_CLOCK_FORMULA_REP_MUL; RH_CLOCK_FORMULA_REP_LETTER]);;

let RH_CLOCK_FORMULA_PACKED_EXPO = prove
 (`!p (c:C->bool) t.
        rh_clock_formula_setup p c t
        ==> rh_clock_formula_packed p c t 1 rh_clock_formula_charge_zero
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  REWRITE_TAC[rh_clock_formula_packed; RH_CLOCK_FORMULA_PACKED_CHARGE_ID] THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_EXPO; RH_CLOCK_MATRIX_SRING] THEN
  SUBGOAL_THEN
   `rh_clock_formula_charge s =
    rh_clock_formula_charge (rh_clock_window_mset_of_list
                              (rh_clock_window_mset_to_list
                                 (s:rh_clock_letter->num)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; rh_clock_window_mset_of_list; RH_CLOCK_WINDOW_MSET_TO_LIST];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_EXPO_LIST THEN ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_TO_LIST;
    LENGTH_EQ_NIL; MEM_FILTER; MEM]);;

let RH_CLOCK_FORMULA_PACKED_SUB = prove
 (`!p (c:C->bool) t n ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R) g.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n ch f /\
        rh_clock_formula_packed p c t n ch g /\
        0 < rh_clock_formula_charge_deg ch
        ==> rh_clock_formula_packed p c t (n + 1) ch
              (\r TT. sring_sub
                        (rh_clock_window_series (rh_clock_matrix_sring r c))
                        (f r TT) (g r TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_packed] THEN STRIP_TAC THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_DEF_COEFF_SUB; sring_sub; RH_CLOCK_MATRIX_SRING] THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_REP_ADD THEN
  ASM_SIMP_TAC[RH_CLOCK_FORMULA_REP_NEG; RH_CLOCK_FORMULA_CHARGE_ADD_DEG;
               ARITH_RULE `0 < a ==> 0 < a + b`]);;

let RH_CLOCK_FORMULA_PACKED_CHARGE_AC4 = prove
 (`!a b c d.
        rh_clock_formula_charge_add (rh_clock_formula_charge_add a b)
          (rh_clock_formula_charge_add c d) =
        rh_clock_formula_charge_add (rh_clock_formula_charge_add a c)
          (rh_clock_formula_charge_add b d)`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_CHARGE_EXT; RH_CLOCK_FORMULA_CHARGE_ADD_DEG;
    RH_CLOCK_FORMULA_CHARGE_ADD_LOW; RH_CLOCK_FORMULA_CHARGE_ADD_SCALED;
    RH_CLOCK_FORMULA_CHARGE_ADD_FORCE]);;

let RH_CLOCK_FORMULA_PACKED_AT = prove
 (`!p (c:C->bool) t n ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R) s.
        rh_clock_formula_packed p c t n ch f /\ rh_clock_window_multiset s /\
        (!l. ~(s l = 0) ==> l IN rh_clock_letters (rh_clock_params_big_b p)) /\
        rh_clock_window_mset_card s <= 2 * rh_clock_params_k p
        ==> rh_clock_formula_rep p c t n
              (rh_clock_formula_charge_add ch (rh_clock_formula_charge s))
              (\r TT. rh_clock_window_series_coeff s (f r TT))`,
  SIMP_TAC[rh_clock_formula_packed]);;

let RH_CLOCK_FORMULA_PACKED_AT_EMPTY = prove
 (`!p (c:C->bool) t n ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R).
        rh_clock_formula_packed p c t n ch f
        ==> rh_clock_formula_rep p c t n ch
              (\r TT. rh_clock_window_series_coeff rh_clock_window_mset_empty
                        (f r TT))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `ch:rh_clock_formula_charge`;
                 `f:R sring->(rh_clock_letter->C->C->R)->
                    (rh_clock_letter->num)->C->C->R`;
                 `rh_clock_window_mset_empty:rh_clock_letter->num`]
    RH_CLOCK_FORMULA_PACKED_AT) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_FORMULA_CHARGE_ZERO_EMPTY;
    RH_CLOCK_FORMULA_PACKED_CHARGE_ID; rh_clock_window_mset_empty; rh_clock_window_mset_card;
    EMPTY_GSPEC; NSUM_CLAUSES; LE_0]);;

let RH_CLOCK_FORMULA_PACKED_SPLIT = prove
 (`!s t:rh_clock_letter->num.
        rh_clock_window_multiset s /\ rh_clock_window_mset_le t s
        ==> rh_clock_window_multiset t /\
            rh_clock_window_multiset (rh_clock_window_mset_sub s t) /\
            rh_clock_formula_charge s =
            rh_clock_formula_charge_add (rh_clock_formula_charge t)
              (rh_clock_formula_charge (rh_clock_window_mset_sub s t)) /\
            rh_clock_window_mset_card s =
            rh_clock_window_mset_card t +
            rh_clock_window_mset_card (rh_clock_window_mset_sub s t) /\
            (!l. ~(t l = 0) ==> ~(s l = 0)) /\
            (!l. ~(rh_clock_window_mset_sub s t l = 0) ==> ~(s l = 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_clock_formula_charge s =
                rh_clock_formula_charge_add (rh_clock_formula_charge t)
                  (rh_clock_formula_charge (rh_clock_window_mset_sub s t))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(s:rh_clock_letter->num) =
      (\x. t x + rh_clock_window_mset_sub s t x)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; rh_clock_window_mset_sub] THEN
      ASM_MESON_TAC[ARITH_RULE `t <= s ==> t + (s - t) = s:num`;
        rh_clock_window_mset_le];
      MATCH_MP_TAC RH_CLOCK_FORMULA_CHARGE_ADD_MSET THEN
      ASM_SIMP_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_CHARGE_DEG; RH_CLOCK_FORMULA_CHARGE_ADD_DEG;
    rh_clock_window_mset_sub; RH_CLOCK_WINDOW_MULTISET_CLAUSES; rh_clock_window_mset_le]);;

let RH_CLOCK_FORMULA_PACKED_BINOM_LE = prove
 (`!n k. binom(n,k) <= 2 EXP n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k:num <= n` THENL
   [MP_TAC(SPECL [`n:num`; `1`; `1`] BINOMIAL_THEOREM) THEN
    REWRITE_TAC[EXP_ONE; MULT_CLAUSES; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`{k:num}`; `0..n`; `\k. binom(n,k)`]
      NSUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG; LE_0; NSUM_SING];
    ASM_SIMP_TAC[BINOM_LT; GSYM NOT_LE; LE_0]]);;

let RH_CLOCK_FORMULA_PACKED_CHOOSE_LE = prove
 (`!s t:rh_clock_letter->num.
        rh_clock_window_multiset s
        ==> rh_clock_window_mset_choose s t <= 2 EXP rh_clock_window_mset_card s`,
  ASM_SMT_TAC[rh_clock_window_multiset; rh_clock_window_mset_choose; rh_clock_window_mset_card;
    EXP_NSUM; NPRODUCT_LE; RH_CLOCK_FORMULA_PACKED_BINOM_LE]);;

let RH_CLOCK_FORMULA_PACKED_MAT_OF_NUM = prove
 (`!(r:R sring) (c:C->bool) k.
        FINITE c
        ==> sring_of_num (rh_clock_matrix_sring r c) k =
            rh_clock_matrix_diagonal r c (\i. sring_of_num r k)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[sring_of_num; RH_CLOCK_MATRIX_SRING] THENL
   [REWRITE_TAC[rh_clock_matrix_zero; rh_clock_matrix_diagonal; COND_ID];
    REWRITE_TAC[rh_clock_matrix_add; rh_clock_matrix_one;
                rh_clock_matrix_diagonal; RESTRICTION_EXTENSION] THEN
    ASM_SMT_TAC[RESTRICTION; SRING_ADD_LZERO; SRING_0]]);;

let RH_CLOCK_FORMULA_PACKED_LETTERS_CARD = prove
 (`!p (c:C->bool) s.
        rh_clock_window_multiset s /\
        (!l. ~(s l = 0) ==> l IN rh_clock_letters (rh_clock_params_big_b p)) /\
        rh_clock_window_mset_card s <= 2 * rh_clock_params_k p
        ==> FINITE {t | rh_clock_window_mset_le t s} /\
            CARD {t | rh_clock_window_mset_le t s} <=
            rh_clock_formula_setup_base p c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_clock_letters (rh_clock_params_big_b p)`;
                 `s:rh_clock_letter->num`; `2 * rh_clock_params_k p`]
    RH_CLOCK_WINDOW_CARD_ANTIDIAGONAL_LE) THEN
  ASM_REWRITE_TAC[RH_CLOCK_LETTER_CARD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS
   `(2 * rh_clock_params_k p + 1) EXP (2 * rh_clock_params_big_b p + 4)` THEN
  ASM_SMT_TAC[LE_TRANS; LE_EXP; rh_clock_formula_setup_base]);;

let RH_CLOCK_FORMULA_PACKED_MUL = prove
 (`!p (c:C->bool) t n ch ch'
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R) g.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n ch f /\
        rh_clock_formula_packed p c t n ch' g
        ==> rh_clock_formula_packed p c t (n + 2)
              (rh_clock_formula_charge_add ch ch')
              (\r TT. sring_mul
                        (rh_clock_window_series (rh_clock_matrix_sring r c))
                        (f r TT) (g r TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  REWRITE_TAC[rh_clock_formula_packed] THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `s = rh_clock_window_mset_empty:rh_clock_letter->num` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[RH_CLOCK_FORMULA_CHARGE_ZERO_EMPTY;
                RH_CLOCK_FORMULA_PACKED_CHARGE_ID] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_REP_MONO THEN EXISTS_TAC `n:num` THEN
    REWRITE_TAC[ARITH_RULE `n <= n + 2`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_C_REP_CONG THEN
    EXISTS_TAC
     `\(r:R sring) (TT:rh_clock_letter->C->C->R).
        rh_clock_matrix_mul r (c:C->bool)
          (rh_clock_window_series_coeff rh_clock_window_mset_empty
             ((f:R sring->(rh_clock_letter->C->C->R)->
                 (rh_clock_letter->num)->C->C->R) r TT))
          (rh_clock_window_series_coeff rh_clock_window_mset_empty
             ((g:R sring->(rh_clock_letter->C->C->R)->
                 (rh_clock_letter->num)->C->C->R) r TT))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_FORMULA_REP_MUL; RH_CLOCK_FORMULA_PACKED_AT_EMPTY];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_FORMULA_C_REP_EVAL; RH_CLOCK_FORMULA_PACKED_AT_EMPTY;
      RH_CLOCK_WINDOW_DEF_COEFF_MUL_EMPTY; RH_CLOCK_MATRIX_SRING];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_FORMULA_PACKED_LETTERS_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < rh_clock_window_mset_card (s:rh_clock_letter->num)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_FORMULA_PACKED_CARD_POS]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `n + 2 = (n + 1) + 1`] THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_C_REP_CONG THEN
  EXISTS_TAC
   `\(r:R sring) (TT:rh_clock_letter->C->C->R).
      sring_sum (rh_clock_matrix_sring r c)
        {u | rh_clock_window_mset_le u (s:rh_clock_letter->num)}
        (\u. rh_clock_matrix_smul r (c:C->bool)
               (sring_of_num r (rh_clock_window_mset_choose s u))
               (rh_clock_matrix_mul r c
                  (rh_clock_window_series_coeff u
                     ((f:R sring->(rh_clock_letter->C->C->R)->
                         (rh_clock_letter->num)->C->C->R) r TT))
                  (rh_clock_window_series_coeff
                     (rh_clock_window_mset_sub s u)
                     ((g:R sring->(rh_clock_letter->C->C->R)->
                         (rh_clock_letter->num)->C->C->R) r TT))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_FORMULA_REP_SUM THEN
    ASM_REWRITE_TAC[RH_CLOCK_FORMULA_CHARGE_ADD_DEG;
                    RH_CLOCK_FORMULA_CHARGE_DEG] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `0 < c ==> 0 < (a + b) + c:num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:rh_clock_letter->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_REP_NSMUL THEN ASM_SIMP_TAC[RH_CLOCK_FORMULA_PACKED_SPLIT] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[RH_CLOCK_FORMULA_PACKED_CHARGE_AC4] THEN
      MATCH_MP_TAC RH_CLOCK_FORMULA_REP_MUL THEN ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_AT;
        RH_CLOCK_FORMULA_PACKED_SPLIT];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS `2 EXP rh_clock_window_mset_card (s:rh_clock_letter->num)` THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_PACKED_CHOOSE_LE; RH_CLOCK_FORMULA_PACKED_SPLIT;
      RH_CLOCK_FORMULA_CHARGE_ADD_DEG; RH_CLOCK_FORMULA_CHARGE_DEG] THEN
    TRANS_TAC LE_TRANS
     `rh_clock_formula_setup_base p (c:C->bool) EXP
      rh_clock_window_mset_card (s:rh_clock_letter->num)` THEN
    ASM_SMT_TAC[EXP_MONO_LE_IMP; RH_CLOCK_FORMULA_SETUP_BASE_GE; LE_EXP;
      RH_CLOCK_FORMULA_PACKED_SPLIT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_COEFF_MUL; SRING_SUM_EQ;
    RH_CLOCK_MATRIX_SRING; RH_CLOCK_FORMULA_PACKED_MAT_OF_NUM; RH_CLOCK_FORMULA_M_DIAG_CONST;
    SRING_OF_NUM; RH_CLOCK_MATRIX_OPS_IN]);;

let RH_CLOCK_FORMULA_PACKED_CUT = prove
 (`!p (c:C->bool) t n ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R)
    side u offset.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n ch f /\
        0 < rh_clock_formula_charge_deg ch
        ==> rh_clock_formula_packed p c t (n + 1) ch
              (\r TT. rh_clock_window_cut r c side t u offset (f r TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_packed] THEN STRIP_TAC THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_COEFF_CUT] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_REP_MASKED; RH_CLOCK_FORMULA_CHARGE_ADD_DEG]);;

let RH_CLOCK_FORMULA_PACKED_CORRECT = prove
 (`!p (c:C->bool) t n
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R)
    side u.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n rh_clock_formula_charge_zero f /\
        (!r TT. rh_clock_formula_input p c r TT
                ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
                      (f r TT) = rh_clock_matrix_one r c)
        ==> rh_clock_formula_packed p c t (n + 1) rh_clock_formula_charge_zero
              (\r TT. sring_sub
                        (rh_clock_window_series (rh_clock_matrix_sring r c))
                        (sring_1 (rh_clock_window_series
                                    (rh_clock_matrix_sring r c)))
                        (rh_clock_window_cut r c side t u 0
                           (sring_sub (rh_clock_window_series
                                         (rh_clock_matrix_sring r c))
                              (f r TT)
                              (sring_1 (rh_clock_window_series
                                          (rh_clock_matrix_sring r c))))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_packed] THEN STRIP_TAC THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_DEF_COEFF_SUB; RH_CLOCK_WINDOW_COEFF_CUT;
               RH_CLOCK_WINDOW_SERIES; rh_clock_window_series_one] THEN
  REWRITE_TAC[GSYM rh_clock_window_series_one] THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ONE] THEN
  ASM_CASES_TAC `s = rh_clock_window_mset_empty:rh_clock_letter->num` THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[RH_CLOCK_FORMULA_CHARGE_ZERO_EMPTY;
                RH_CLOCK_FORMULA_PACKED_CHARGE_ID] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_C_REP_CONG THEN
    EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_matrix_one r (c:C->bool)` THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_REP_ONE] THEN
    ASM_SMT_TAC[RH_CLOCK_MATRIX_SRING; SRING_SUB_REFL; SRING_1; RH_CLOCK_WINDOW_DEF_MASK_SRING_0;
      SRING_SUB_RZERO];
    MATCH_MP_TAC RH_CLOCK_FORMULA_C_REP_CONG THEN
    EXISTS_TAC
     `\(r:R sring) (TT:rh_clock_letter->C->C->R).
        rh_clock_matrix_neg r (c:C->bool)
          (rh_clock_mask r c
             (\i j. rh_clock_window_side_allows side u
                      (rh_clock_window_mset_card (s:rh_clock_letter->num) + 0)
                      ((t:C->real) i - t j))
             (rh_clock_window_series_coeff s
                ((f:R sring->(rh_clock_letter->C->C->R)->
                    (rh_clock_letter->num)->C->C->R) r TT)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_FORMULA_REP_NEG THEN ASM_SIMP_TAC[RH_CLOCK_FORMULA_REP_MASKED;
        RH_CLOCK_FORMULA_CHARGE_ADD_DEG; RH_CLOCK_FORMULA_CHARGE_ZERO;
        RH_CLOCK_FORMULA_CHARGE_DEG; ADD_CLAUSES; RH_CLOCK_FORMULA_PACKED_CARD_POS];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_FORMULA_C_REP_EVAL; RH_CLOCK_MATRIX_SRING; SRING_SUB_RZERO;
      SRING_SUB_LZERO; RH_CLOCK_MASK]]);;

(* ------------------------------------------------------------------------- *)
(* The Newton iteration, the factors and the pad insertion.                  *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_FORMULA_PACKED_MUL0 = prove
 (`!p (c:C->bool) t n
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R) g.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n rh_clock_formula_charge_zero f /\
        rh_clock_formula_packed p c t n rh_clock_formula_charge_zero g
        ==> rh_clock_formula_packed p c t (n + 2) rh_clock_formula_charge_zero
              (\r TT. sring_mul
                        (rh_clock_window_series (rh_clock_matrix_sring r c))
                        (f r TT) (g r TT))`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MUL; RH_CLOCK_FORMULA_PACKED_CHARGE_ID]);;

let RH_CLOCK_FORMULA_PACKED_MEM_TO_LIST = prove
 (`!(s:rh_clock_letter->num) x.
        rh_clock_window_multiset s /\ MEM x (rh_clock_window_mset_to_list s)
        ==> ~(s x = 0)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_TO_LIST; LENGTH_EQ_NIL; MEM_FILTER; MEM]);;

let RH_CLOCK_FORMULA_PACKED_LOC_MUL = prove
 (`!(rr:R sring) X (F1:(rh_clock_letter->num)->R) F2 G1 G2.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> rh_clock_window_series_coeff s F1 =
                 rh_clock_window_series_coeff s F2) /\
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> rh_clock_window_series_coeff s G1 =
                 rh_clock_window_series_coeff s G2)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_coeff s
                      (sring_mul (rh_clock_window_series rr) F1 G1) =
                    rh_clock_window_series_coeff s
                      (sring_mul (rh_clock_window_series rr) F2 G2)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_COEFF_MUL; SRING_SUM_EQ;
    RH_CLOCK_FORMULA_PACKED_SPLIT]);;

let RH_CLOCK_FORMULA_PACKED_LOC_SUB = prove
 (`!(rr:R sring) X (F1:(rh_clock_letter->num)->R) F2 G1 G2.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> rh_clock_window_series_coeff s F1 =
                 rh_clock_window_series_coeff s F2) /\
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> rh_clock_window_series_coeff s G1 =
                 rh_clock_window_series_coeff s G2)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_coeff s
                      (sring_sub (rh_clock_window_series rr) F1 G1) =
                    rh_clock_window_series_coeff s
                      (sring_sub (rh_clock_window_series rr) F2 G2)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_DEF_COEFF_SUB]);;

let RH_CLOCK_FORMULA_PACKED_LOC_CUT = prove
 (`!(r:R sring) (c:C->bool) side t u n X
    (F1:(rh_clock_letter->num)->C->C->R) F2.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> rh_clock_window_series_coeff s F1 =
                 rh_clock_window_series_coeff s F2)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_coeff s
                      (rh_clock_window_cut r c side t u n F1) =
                    rh_clock_window_series_coeff s
                      (rh_clock_window_cut r c side t u n F2)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_COEFF_CUT]);;

let RH_CLOCK_FORMULA_PACKED_LOC_EXPO = prove
 (`!(rr:R sring) X (TT1:rh_clock_letter->R) TT2.
        (!x. x IN X ==> TT1 x = TT2 x)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_coeff s
                      (rh_clock_window_series_expo rr TT1) =
                    rh_clock_window_series_coeff s
                      (rh_clock_window_series_expo rr TT2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:rh_clock_letter->num` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_EXPO] THEN
  ASM_SMT_TAC[MAP_EQ; ALL_MEM; RH_CLOCK_FORMULA_PACKED_MEM_TO_LIST]);;

let RH_CLOCK_FORMULA_PACKED_LOC_ITERATE = prove
 (`!(r:R sring) (c:C->bool) t u X (TT1:rh_clock_letter->C->C->R) TT2.
        (!x. x IN X ==> TT1 x = TT2 x)
        ==> !n. (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                     ==> rh_clock_window_series_coeff s
                           (FST(rh_clock_window_iterate r c t u TT1 n)) =
                         rh_clock_window_series_coeff s
                           (FST(rh_clock_window_iterate r c t u TT2 n))) /\
                (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                     ==> rh_clock_window_series_coeff s
                           (SND(rh_clock_window_iterate r c t u TT1 n)) =
                         rh_clock_window_series_coeff s
                           (SND(rh_clock_window_iterate r c t u TT2 n)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[rh_clock_window_iterate; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_LOC_MUL ORELSE
          MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_LOC_SUB ORELSE
          MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_LOC_CUT ORELSE
          MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_LOC_EXPO) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[]);;

let RH_CLOCK_FORMULA_PACKED_LOC_FAST = prove
 (`!(r:R sring) (c:C->bool) t u X (TT1:rh_clock_letter->C->C->R) TT2 s.
        (!x. x IN X ==> TT1 x = TT2 x) /\ rh_clock_window_multiset s /\
        (!x. ~(s x = 0) ==> x IN X)
        ==> rh_clock_window_series_coeff s (rh_clock_window_fast r c t u TT1) =
            rh_clock_window_series_coeff s (rh_clock_window_fast r c t u TT2) /\
            rh_clock_window_series_coeff s (rh_clock_window_slow r c t u TT1) =
            rh_clock_window_series_coeff s (rh_clock_window_slow r c t u TT2)`,
  ASM_SMT_TAC[rh_clock_window_fast; rh_clock_window_slow; RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF;
    RH_CLOCK_FORMULA_PACKED_LOC_ITERATE]);;

let RH_CLOCK_FORMULA_PACKED_NEWTON = prove
 (`!p (c:C->bool) t u n.
        rh_clock_formula_setup p c t
        ==> rh_clock_formula_packed p c t (7 * n + 1)
              rh_clock_formula_charge_zero
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  FST (rh_clock_window_iterate r c t u TT n)) /\
            rh_clock_formula_packed p c t (7 * n + 1)
              rh_clock_formula_charge_zero
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  SND (rh_clock_window_iterate r c t u TT n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[rh_clock_window_iterate; RH_CLOCK_FORMULA_PACKED_ONE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[rh_clock_window_iterate; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `rh_clock_formula_packed p c t (7 * n + 5) rh_clock_formula_charge_zero
      (\(r:R sring) (TT:rh_clock_letter->C->C->R).
         sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
           (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (FST(rh_clock_window_iterate r c t u TT n))
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))
           (SND(rh_clock_window_iterate r c t u TT n)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `7 * n + 5 = (7 * n + 3) + 2`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MUL0 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `7 * n + 3 = (7 * n + 1) + 2`] THEN
      MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MUL0 THEN ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MONO;
        RH_CLOCK_FORMULA_PACKED_EXPO];
      ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MONO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:R sring) (TT:rh_clock_letter->C->C->R).
      rh_clock_formula_input p c r TT
      ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
            (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
               (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                  (FST(rh_clock_window_iterate r c t u TT n))
                  (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))
               (SND(rh_clock_window_iterate r c t u TT n))) =
          rh_clock_matrix_one r c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_DEF_COEFF_MUL_EMPTY; RH_CLOCK_WINDOW_COEFF_ITERATE_EMPTY;
     RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY; RH_CLOCK_MATRIX_SRING; SRING_1; SRING_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `7 * SUC n + 1 = ((7 * n + 5) + 1) + 2`] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MUL0 THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  FIRST [MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_CORRECT THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MONO THEN
         EXISTS_TAC `7 * n + 1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let RH_CLOCK_FORMULA_PACKED_FACTORS = prove
 (`!p (c:C->bool) t u n.
        rh_clock_formula_setup p c t /\
        2 * rh_clock_params_k p < 2 EXP n
        ==> rh_clock_formula_packed p c t (7 * n + 1)
              rh_clock_formula_charge_zero
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_window_fast r c t u TT) /\
            rh_clock_formula_packed p c t (7 * n + 1)
              rh_clock_formula_charge_zero
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_window_slow r c t u TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_FORMULA_PACKED_NEWTON) THEN
  ASM_REWRITE_TAC[rh_clock_formula_packed] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `s:rh_clock_letter->num` THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_C_REP_CONG THENL
   [EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_window_series_coeff s
                    (FST(rh_clock_window_iterate r (c:C->bool) t u TT n))`;
    EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_window_series_coeff s
                    (SND(rh_clock_window_iterate r (c:C->bool) t u TT n))`] THEN
  (ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `TT' = \x. if x IN rh_clock_letters (rh_clock_params_big_b p)
              then (TT:rh_clock_letter->C->C->R) x
              else rh_clock_matrix_zero (r:R sring) (c:C->bool)` THEN
  SUBGOAL_THEN `!x. x IN rh_clock_letters (rh_clock_params_big_b p)
                    ==> (TT:rh_clock_letter->C->C->R) x = TT' x`
  ASSUME_TAC THENL [EXPAND_TAC "TT'" THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `u:real`;
                 `TT':rh_clock_letter->C->C->R`; `n:num`;
                 `s:rh_clock_letter->num`] RH_CLOCK_WINDOW_COEFF_ITERATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_MATRIX_OPS_IN; rh_clock_formula_input];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `u:real`;
                 `rh_clock_letters (rh_clock_params_big_b p)`;
                 `TT:rh_clock_letter->C->C->R`; `TT':rh_clock_letter->C->C->R`]
    RH_CLOCK_FORMULA_PACKED_LOC_ITERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `u:real`;
                 `rh_clock_letters (rh_clock_params_big_b p)`;
                 `TT:rh_clock_letter->C->C->R`; `TT':rh_clock_letter->C->C->R`;
                 `s:rh_clock_letter->num`] RH_CLOCK_FORMULA_PACKED_LOC_FAST) THEN
  ASM_SIMP_TAC[]));;

let RH_CLOCK_FORMULA_PACKED_MULL = prove
 (`!p (c:C->bool) t n ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R) g.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n rh_clock_formula_charge_zero f /\
        rh_clock_formula_packed p c t n ch g
        ==> rh_clock_formula_packed p c t (n + 2) ch
              (\r TT. sring_mul
                        (rh_clock_window_series (rh_clock_matrix_sring r c))
                        (f r TT) (g r TT))`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MUL; RH_CLOCK_FORMULA_PACKED_CHARGE_ID]);;

let RH_CLOCK_FORMULA_PACKED_MULR = prove
 (`!p (c:C->bool) t n ch
    (f:R sring->(rh_clock_letter->C->C->R)->(rh_clock_letter->num)->C->C->R) g.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_packed p c t n ch f /\
        rh_clock_formula_packed p c t n rh_clock_formula_charge_zero g
        ==> rh_clock_formula_packed p c t (n + 2) ch
              (\r TT. sring_mul
                        (rh_clock_window_series (rh_clock_matrix_sring r c))
                        (f r TT) (g r TT))`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MUL; RH_CLOCK_FORMULA_PACKED_CHARGE_ID]);;

let RH_CLOCK_FORMULA_PACKED_INSERT = prove
 (`!p (c:C->bool) t n j.
        rh_clock_formula_setup p c t /\
        2 * rh_clock_params_k p < 2 EXP n /\ j < rh_clock_params_big_b p
        ==> rh_clock_formula_packed p c t (7 * n + 11)
              (rh_clock_formula_charge_mk 1 0 1 T)
              (\(r:R sring) (TT:rh_clock_letter->C->C->R).
                  rh_clock_window_insert_window r c t (rh_clock_params_a p)
                    (rh_clock_params_b p) TT (rh_clock_letter_pad j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_CLOCK_FORMULA_PACKED_SETUP_FINITE) THEN
  ABBREV_TAC `sh = rh_clock_formula_charge_mk 1 0 1 T` THEN
  SUBGOAL_THEN `0 < rh_clock_formula_charge_deg sh` ASSUME_TAC THENL
   [EXPAND_TAC "sh" THEN REWRITE_TAC[rh_clock_formula_charge_deg] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. rh_clock_formula_packed p c t (7 * n + 3) rh_clock_formula_charge_zero
          (\(r:R sring) (TT:rh_clock_letter->C->C->R).
             sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
               (rh_clock_window_fast r c t u TT)
               (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ARITH_RULE `7 * n + 3 = (7 * n + 1) + 2`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MUL0 THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_PACKED_FACTORS] THEN
    ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MONO; RH_CLOCK_FORMULA_PACKED_EXPO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_formula_packed p c t (7 * n + 5) rh_clock_formula_charge_zero
      (\(r:R sring) (TT:rh_clock_letter->C->C->R).
         rh_clock_window_window r c t (rh_clock_params_a p)
           (rh_clock_params_b p) TT)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_window_window;
                ARITH_RULE `7 * n + 5 = (7 * n + 3) + 2`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MUL0 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MONO THEN ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_FACTORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. rh_clock_formula_packed p c t (7 * n + 8) sh
          (\(r:R sring) (TT:rh_clock_letter->C->C->R).
             rh_clock_window_mark r c t u TT
               (rh_clock_mask r c (\i i'. rh_clock_params_a p <= t i - t i')
                  (TT (rh_clock_letter_pad j))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[rh_clock_window_mark; ARITH_RULE `7 * n + 8 = (7 * n + 7) + 1`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_CUT THEN
    ASM_REWRITE_TAC[ARITH_RULE `7 * n + 7 = (7 * n + 5) + 2`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MULR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MONO THEN EXISTS_TAC `7 * n + 1` THEN
      ASM_SIMP_TAC[RH_CLOCK_FORMULA_PACKED_FACTORS] THEN ARITH_TAC] THEN
    REWRITE_TAC[ARITH_RULE `7 * n + 5 = (7 * n + 3) + 2`] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MULL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_CONST THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_CLOCK_FORMULA_REP_MONO THEN EXISTS_TAC `1` THEN
    ASM_SMT_TAC[RH_CLOCK_FORMULA_REP_MASKED_PAD];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_insert_window; LET_DEF; LET_END_DEF;
    ARITH_RULE `7 * n + 11 = (7 * n + 10) + 1`] THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_SUB THEN ASM_REWRITE_TAC[ARITH_RULE `7 * n + 10 = (7 * n +
    8) + 2`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MULL;
    MATCH_MP_TAC RH_CLOCK_FORMULA_PACKED_MULR] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_PACKED_MONO]);;
