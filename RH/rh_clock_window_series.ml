(* ========================================================================= *)
(* Polarized series: multivariate Hurwitz series indexed by multisets of     *)
(* slot colors, with coefficients in a ring that need not be commutative;    *)
(* products carry binomial factors. Formal derivative D, constants, pull     *)
(* back of colors, and the polarized exponential.                            *)
(*                                                                           *)
(* Multisets. A multiset is a count function s:A->num with finite support    *)
(* (rh_clock_window_multiset s). Helpers: rh_clock_window_mset_empty,        *)
(* _cons x s (s with one more x), _card, _map (pushforward along a map),     *)
(* _replicate n x, _le (pointwise), _sub (pointwise cut-off subtraction),    *)
(* _choose s t (the product over the support of the binomials of the         *)
(* counts: the multiplicity of the pair (t, s - t) among the splittings of   *)
(* s), and _to_list s (some list with the counts of s).                      *)
(*                                                                           *)
(* Series. The coefficient ring is an sring r (FLT/srings.ml). A             *)
(* series is a function f:(A->num)->R; the series ring                       *)
(* rh_clock_window_series r is an sring (RH_CLOCK_WINDOW_SERIES) whose       *)
(* carrier is the f with coefficients in the carrier of r at every multiset  *)
(* and ARB elsewhere; its operations are rh_clock_window_series_zero, _one,  *)
(* _neg, _add, _mul. The coefficient of f at s is f s                        *)
(* (rh_clock_window_series_coeff); the series with given coefficients, the   *)
(* derivative D x, the constants, the pull back and the polarized            *)
(* exponential are rh_clock_window_series_of_coeff, _d, _const, _pull,       *)
(* _expo. The product of a list is ITLIST of sring_mul.                      *)
(*                                                                           *)
(* Coefficient identities hold at multisets s; series arguments are          *)
(* elements of the carrier and letters TT x are in the carrier of r. That    *)
(* the letters commute is the commutation of sring_mul. The coefficient of   *)
(* the product (RH_CLOCK_WINDOW_SERIES_COEFF_MUL) is the sum over the        *)
(* submultisets t of s with the multiplicity                                 *)
(* rh_clock_window_mset_choose s t.                                          *)
(*                                                                           *)
(* Order: the ring theorem RH_CLOCK_WINDOW_SERIES is placed at the end of    *)
(* the file; its proof (associativity via the Leibniz rule) uses the         *)
(* coefficient lemmas.                                                       *)
(*                                                                           *)
(* Priority: prioritize_num (counts); ring elements are typed.               *)
(* ========================================================================= *)
(* Pruned for this repository: 83 of the 92 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "FLT/srings.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite multisets as count functions.                                      *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_multiset = new_definition
 `rh_clock_window_multiset (s:A->num) <=> FINITE {x | ~(s x = 0)}`;;

let rh_clock_window_mset_empty = new_definition
 `rh_clock_window_mset_empty:A->num = \x. 0`;;

let rh_clock_window_mset_cons = new_definition
 `rh_clock_window_mset_cons (x:A) (s:A->num) =
        \y. if y = x then s y + 1 else s y`;;

let rh_clock_window_mset_card = new_definition
 `rh_clock_window_mset_card (s:A->num) = nsum {x | ~(s x = 0)} s`;;

let rh_clock_window_mset_map = new_definition
 `rh_clock_window_mset_map (sg:B->A) (s:B->num) =
        \y. nsum {x | ~(s x = 0) /\ sg x = y} s`;;

let rh_clock_window_mset_replicate = new_definition
 `rh_clock_window_mset_replicate (n:num) (x:A) = \y. if y = x then n else 0`;;

let rh_clock_window_mset_le = new_definition
 `rh_clock_window_mset_le (t:A->num) s <=> !x. t x <= s x`;;

let rh_clock_window_mset_sub = new_definition
 `rh_clock_window_mset_sub (s:A->num) t = \x. s x - t x`;;

let rh_clock_window_mset_choose = new_definition
 `rh_clock_window_mset_choose (s:A->num) t =
        nproduct {x | ~(s x = 0)} (\x. binom(s x,t x))`;;

let rh_clock_window_mset_to_list = new_definition
 `rh_clock_window_mset_to_list (s:A->num) =
        @l. !x. LENGTH (FILTER (\y. y = x) l) = s x`;;

let rh_clock_window_mset_of_list = new_definition
 `rh_clock_window_mset_of_list (l:A list) =
        \x. LENGTH (FILTER (\y. y = x) l)`;;

let RH_CLOCK_WINDOW_MULTISET_CLAUSES = prove
 (`rh_clock_window_multiset (rh_clock_window_mset_empty:A->num) /\
   (!x s:A->num. rh_clock_window_multiset s
                 ==> rh_clock_window_multiset
                       (rh_clock_window_mset_cons x s)) /\
   (!n x:A. rh_clock_window_multiset (rh_clock_window_mset_replicate n x)) /\
   (!(sg:B->A) s. rh_clock_window_multiset s
                  ==> rh_clock_window_multiset
                        (rh_clock_window_mset_map sg s)) /\
   (!s t:A->num. rh_clock_window_multiset s
                 ==> rh_clock_window_multiset (rh_clock_window_mset_sub s t)) /\
   (!s t:A->num. rh_clock_window_multiset s /\ rh_clock_window_mset_le t s
                 ==> rh_clock_window_multiset t)`,
  REWRITE_TAC[rh_clock_window_multiset] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THENL
   [REWRITE_TAC[rh_clock_window_mset_empty; EMPTY_GSPEC; FINITE_EMPTY];
    DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(x:A) INSERT {y | ~(s y = 0)}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; SUBSET; IN_INSERT; IN_ELIM_THM;
                    rh_clock_window_mset_cons] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{x:A}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; IN_ELIM_THM;
                rh_clock_window_mset_replicate] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (sg:B->A) {x | ~(s x = 0)}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE; IN_ELIM_THM; rh_clock_window_mset_map] THEN
    ASM_SMT_TAC[NSUM_EQ_0];
    DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:A | ~(s x = 0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; rh_clock_window_mset_sub] THEN ARITH_TAC;
    ASM_SMT_TAC[rh_clock_window_mset_le; FINITE_SUBSET]]);;

let RH_CLOCK_WINDOW_FILTER_REPLICATE = prove
 (`!n (a:A) x. LENGTH (FILTER (\y. y = x) (REPLICATE n a)) =
               if a = x then n else 0`,
  INDUCT_TAC THEN ASM_SMT_TAC[REPLICATE; FILTER; LENGTH]);;

let RH_CLOCK_WINDOW_MSET_LIST_EXISTS = prove
 (`!S. FINITE S
       ==> !s:A->num. {x | ~(s x = 0)} SUBSET S
                      ==> ?l. !x. LENGTH (FILTER (\y. y = x) l) = s x`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET_EMPTY; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FILTER; LENGTH];
    MAP_EVERY X_GEN_TAC [`a:A`; `S:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `\x:A. if x = a then 0 else s x`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `l:A list`) THEN
    EXISTS_TAC `APPEND (REPLICATE ((s:A->num) a) a) l` THEN
    ASM_REWRITE_TAC[FILTER_APPEND; LENGTH_APPEND;
                    RH_CLOCK_WINDOW_FILTER_REPLICATE] THEN
    ASM_SMT_TAC[]]);;

let RH_CLOCK_WINDOW_MSET_TO_LIST = prove
 (`!s:A->num.
        rh_clock_window_multiset s
        ==> !x. LENGTH (FILTER (\y. y = x) (rh_clock_window_mset_to_list s)) =
                s x`,
  ASM_SMT_TAC[rh_clock_window_multiset; rh_clock_window_mset_to_list;
    RH_CLOCK_WINDOW_MSET_LIST_EXISTS]);;

let RH_CLOCK_WINDOW_MSET_FINITE_LE = prove
 (`!s:A->num.
        rh_clock_window_multiset s
        ==> FINITE {t | rh_clock_window_mset_le t s}`,
  REWRITE_TAC[rh_clock_window_multiset; rh_clock_window_mset_le] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f:A->num | (!x. x IN {x | ~(s x = 0)}
                              ==> f x IN {m | m <= nsum {x | ~(s x = 0)} s}) /\
                          (!x. ~(x IN {x | ~(s x = 0)}) ==> f x = 0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[NSUM_DELETE]]);;

(* ------------------------------------------------------------------------- *)
(* The series ring.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_series_carrier = new_definition
 `rh_clock_window_series_carrier (r:R sring) =
        {f:(A->num)->R | (!s. rh_clock_window_multiset s
                              ==> f s IN sring_carrier r) /\
                         (!s. ~rh_clock_window_multiset s ==> f s = ARB)}`;;

let rh_clock_window_series_zero = new_definition
 `rh_clock_window_series_zero (r:R sring) =
        \s:A->num. if rh_clock_window_multiset s then sring_0 r else ARB`;;

let rh_clock_window_series_const = new_definition
 `rh_clock_window_series_const (r:R sring) (a:R) =
        \s:A->num. if rh_clock_window_multiset s
                   then if s = rh_clock_window_mset_empty then a else sring_0 r
                   else ARB`;;

let rh_clock_window_series_one = new_definition
 `rh_clock_window_series_one (r:R sring) =
        rh_clock_window_series_const r (sring_1 r):(A->num)->R`;;

let rh_clock_window_series_neg = new_definition
 `rh_clock_window_series_neg (r:R sring) (f:(A->num)->R) =
        \s. if rh_clock_window_multiset s then sring_neg r (f s) else ARB`;;

let rh_clock_window_series_add = new_definition
 `rh_clock_window_series_add (r:R sring) (f:(A->num)->R) g =
        \s. if rh_clock_window_multiset s then sring_add r (f s) (g s)
            else ARB`;;

let rh_clock_window_series_mul = new_definition
 `rh_clock_window_series_mul (r:R sring) (f:(A->num)->R) g =
        \s. if rh_clock_window_multiset s
            then sring_sum r {t | rh_clock_window_mset_le t s}
                   (\t. sring_mul r
                          (sring_of_num r (rh_clock_window_mset_choose s t))
                          (sring_mul r (f t)
                                       (g (rh_clock_window_mset_sub s t))))
            else ARB`;;

let rh_clock_window_series = new_definition
 `rh_clock_window_series (r:R sring) =
        sring(rh_clock_window_series_carrier r,
              rh_clock_window_series_zero r,
              rh_clock_window_series_one r,
              rh_clock_window_series_neg r,
              rh_clock_window_series_add r,
              rh_clock_window_series_mul r):((A->num)->R)sring`;;

(* RH_CLOCK_WINDOW_SERIES (the series form an sring) is proved at the end    *)
(* of the file, after the coefficient lemmas and the Leibniz rule it uses.   *)

(* ------------------------------------------------------------------------- *)
(* Coefficients and the basic series.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_series_coeff = new_definition
 `rh_clock_window_series_coeff (s:A->num) (f:(A->num)->R) = f s`;;

let rh_clock_window_series_of_coeff = new_definition
 `rh_clock_window_series_of_coeff (p:(A->num)->R) =
        \s. if rh_clock_window_multiset s then p s else ARB`;;

let rh_clock_window_series_d = new_definition
 `rh_clock_window_series_d (x:A) (f:(A->num)->R) =
        \s. if rh_clock_window_multiset s
            then f (rh_clock_window_mset_cons x s) else ARB`;;

let rh_clock_window_series_pull = new_definition
 `rh_clock_window_series_pull (sg:B->A) (f:(A->num)->R) =
        \s. if rh_clock_window_multiset s
            then f (rh_clock_window_mset_map sg s) else ARB`;;

let rh_clock_window_series_expo = new_definition
 `rh_clock_window_series_expo (r:R sring) (TT:A->R) =
        \s. if rh_clock_window_multiset s
            then ITLIST (sring_mul r) (MAP TT (rh_clock_window_mset_to_list s))
                        (sring_1 r)
            else ARB`;;

let RH_CLOCK_WINDOW_MSET_INDUCT = prove
 (`!P:(A->num)->bool.
        P rh_clock_window_mset_empty /\
        (!x s. rh_clock_window_multiset s /\ P s
               ==> P (rh_clock_window_mset_cons x s))
        ==> !s. rh_clock_window_multiset s ==> P s`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step")) THEN
  SUBGOAL_THEN `!S. FINITE S ==> !s:A->num. {x | ~(s x = 0)} SUBSET S ==> P s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FUN_EQ_THM; rh_clock_window_mset_empty];
      MAP_EVERY X_GEN_TAC [`a:A`; `S:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `!n s:A->num. {x | ~(s x = 0)} SUBSET a INSERT S /\ s a = n ==> P s`
       (fun th -> MESON_TAC[th]) THEN
      INDUCT_TAC THENL
       [ASM_SMT_TAC[];
        X_GEN_TAC `s:A->num` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `s = rh_clock_window_mset_cons (a:A) (\y. if y = a then n else s y)`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[FUN_EQ_THM; rh_clock_window_mset_cons];
          ALL_TAC] THEN
        ASM_SMT_TAC[rh_clock_window_multiset; FINITE_SUBSET; FINITE_INSERT]]];
    ASM_SMT_TAC[rh_clock_window_multiset]]);;

let RH_CLOCK_WINDOW_MSET_FACTS = prove
 (`(!(x:A) s t.
       rh_clock_window_mset_le t (rh_clock_window_mset_cons x s) /\
       ~(rh_clock_window_mset_le t s) ==> t x = s x + 1) /\
   (!(x:A) s t.
       rh_clock_window_mset_le t s
       ==> rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) t =
           rh_clock_window_mset_cons x (rh_clock_window_mset_sub s t)) /\
   (!(x:A) s t.
       rh_clock_window_mset_sub (rh_clock_window_mset_cons x s)
                                (rh_clock_window_mset_cons x t) =
       rh_clock_window_mset_sub s t) /\
   (!(x:A) s t.
       rh_clock_window_mset_le (rh_clock_window_mset_cons x t)
                               (rh_clock_window_mset_cons x s) <=>
       rh_clock_window_mset_le t s) /\
   (!(x:A) s t.
       rh_clock_window_mset_le t s
       ==> rh_clock_window_mset_le t (rh_clock_window_mset_cons x s)) /\
   (!(x:A) t t'.
       rh_clock_window_mset_cons x t = rh_clock_window_mset_cons x t' <=>
       t = t') /\
   (!(x:A) t. ~(t x = 0)
              ==> t = rh_clock_window_mset_cons x
                        (\y. if y = x then t y - 1 else t y)) /\
   (!(x:A) s t.
       rh_clock_window_mset_le t (rh_clock_window_mset_cons x s) /\
       ~(t x = 0)
       ==> rh_clock_window_mset_le (\y. if y = x then t y - 1 else t y) s) /\
   (!(x:A) s. ~(rh_clock_window_mset_cons x s = rh_clock_window_mset_empty)) /\
   (!t:A->num. rh_clock_window_mset_le t rh_clock_window_mset_empty <=>
               t = rh_clock_window_mset_empty) /\
   (!s:A->num. rh_clock_window_mset_le rh_clock_window_mset_empty s) /\
   (!s:A->num. rh_clock_window_mset_le s s) /\
   (!s:A->num. rh_clock_window_mset_sub s s = rh_clock_window_mset_empty) /\
   (!s:A->num. rh_clock_window_mset_sub s rh_clock_window_mset_empty = s)`,
  REWRITE_TAC[rh_clock_window_mset_le; rh_clock_window_mset_sub;
              rh_clock_window_mset_cons; rh_clock_window_mset_empty;
              FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

let RH_CLOCK_WINDOW_CHOOSE_SUPERSET = prove
 (`!(s:A->num) t S.
        FINITE S /\ {y | ~(s y = 0)} SUBSET S /\ rh_clock_window_mset_le t s
        ==> rh_clock_window_mset_choose s t = nproduct S (\y. binom(s y,t y))`,
  ASM_SMT_TAC[rh_clock_window_mset_choose; rh_clock_window_mset_le; NPRODUCT_SUPERSET; binom]);;

let RH_CLOCK_WINDOW_CHOOSE_SPLIT = prove
 (`!(x:A) s u t.
        rh_clock_window_multiset s /\ (!y. ~(y = x) ==> u y = s y) /\
        rh_clock_window_mset_le t u
        ==> rh_clock_window_mset_choose u t =
            binom(u x,t x) *
            nproduct ((x INSERT {y | ~(s y = 0)}) DELETE x)
                     (\y. binom(s y,t y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_multiset] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE ((x:A) INSERT {y | ~(s y = 0)}) /\
                x IN x INSERT {y | ~(s y = 0)}`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:A->num`; `t:A->num`; `(x:A) INSERT {y | ~(s y = 0)}`]
    RH_CLOCK_WINDOW_CHOOSE_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM NPRODUCT_DELETE] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[NPRODUCT_EQ]);;

let RH_CLOCK_WINDOW_CHOOSE_PASCAL = prove
 (`!(x:A) s t.
        rh_clock_window_multiset s /\
        rh_clock_window_mset_le t (rh_clock_window_mset_cons x s)
        ==> rh_clock_window_mset_choose (rh_clock_window_mset_cons x s) t =
            (if rh_clock_window_mset_le t s
             then rh_clock_window_mset_choose s t else 0) +
            (if t x = 0 then 0
             else rh_clock_window_mset_choose s
                    (\y. if y = x then t y - 1 else t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = nproduct (((x:A) INSERT {y | ~(s y = 0)}) DELETE x)
                           (\y. binom(s y,t y))` THEN
  MP_TAC(ISPECL [`x:A`; `s:A->num`; `rh_clock_window_mset_cons (x:A) s`;
                 `t:A->num`] RH_CLOCK_WINDOW_CHOOSE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[rh_clock_window_mset_cons]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_clock_window_mset_cons] THEN
  SUBGOAL_THEN
   `(if rh_clock_window_mset_le t s then rh_clock_window_mset_choose s t
     else 0) = binom((s:A->num) x,t x) * Q`
  SUBST1_TAC THENL
   [COND_CASES_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_WINDOW_CHOOSE_SPLIT];
      ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_FACTS; BINOM_LT]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(t:A->num) x = 0` THENL
   [ASM_REWRITE_TAC[binom; ADD_CLAUSES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`x:A`; `s:A->num`; `s:A->num`;
                 `\y. if y = (x:A) then t y - 1 else t y`]
    RH_CLOCK_WINDOW_CHOOSE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(el 7 (CONJUNCTS RH_CLOCK_WINDOW_MSET_FACTS)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `nproduct (((x:A) INSERT {y | ~(s y = 0)}) DELETE x)
      (\y. binom(s y,if y = x then t y - 1 else t y)) = Q`
  SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC NPRODUCT_EQ THEN SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  ASM_SMT_TAC[binom]);;

let RH_CLOCK_WINDOW_SERIES_IN = prove
 (`!(r:R sring) (f:(A->num)->R) s.
        f IN rh_clock_window_series_carrier r /\ rh_clock_window_multiset s
        ==> f s IN sring_carrier r`,
  SIMP_TAC[rh_clock_window_series_carrier; IN_ELIM_THM]);;

let RH_CLOCK_WINDOW_MSET_LE_MULTISET = prove
 (`!s t:A->num. rh_clock_window_multiset s /\ rh_clock_window_mset_le t s
                ==> rh_clock_window_multiset t /\
                    rh_clock_window_multiset (rh_clock_window_mset_sub s t)`,
  MESON_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES]);;

let RH_CLOCK_WINDOW_MSET_DEC_CONS = prove
 (`!(x:A) t. (\y. if y = x then rh_clock_window_mset_cons x t y - 1
                  else rh_clock_window_mset_cons x t y) = t /\
             ~(rh_clock_window_mset_cons x t x = 0)`,
  REWRITE_TAC[rh_clock_window_mset_cons; FUN_EQ_THM] THEN ASM_SMT_TAC[]);;

let RH_CLOCK_WINDOW_COUNT_CLAUSES = prove
 (`(!x:A. LENGTH (FILTER (\y. y = x) []) = 0) /\
   (!(h:A) t x. LENGTH (FILTER (\y. y = x) (CONS h t)) =
                (if h = x then 1 else 0) + LENGTH (FILTER (\y. y = x) t)) /\
   (!(l1:A list) l2 x.
        LENGTH (FILTER (\y. y = x) (APPEND l1 l2)) =
        LENGTH (FILTER (\y. y = x) l1) + LENGTH (FILTER (\y. y = x) l2))`,
  ASM_SMT_TAC[FILTER; LENGTH; FILTER_APPEND; LENGTH_APPEND]);;

let RH_CLOCK_WINDOW_LIST_SPLIT = prove
 (`!(x:A) l. MEM x l ==> ?A B. l = APPEND A (CONS x B)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SMT_TAC[MEM; APPEND]);;

let RH_CLOCK_WINDOW_COUNT_ZERO = prove
 (`!l:A list. (!x. LENGTH (FILTER (\y. y = x) l) = 0) ==> l = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  DISCH_THEN(MP_TAC o SPEC `h:A`) THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_COUNT_CLAUSES] THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_COUNT_MEM = prove
 (`!(x:A) l. ~(LENGTH (FILTER (\y. y = x) l) = 0) ==> MEM x l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_COUNT_CLAUSES; MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]);;

let RH_CLOCK_WINDOW_PROD_ITLIST = prove
 (`!(r:R sring) (TT:A->R) l c.
        (!x. TT x IN sring_carrier r) /\ c IN sring_carrier r
        ==> ITLIST (sring_mul r) (MAP TT l) (sring_1 r) IN sring_carrier r /\
            ITLIST (sring_mul r) (MAP TT l) c =
            sring_mul r (ITLIST (sring_mul r) (MAP TT l) (sring_1 r)) c`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[MAP; ITLIST; SRING_1; SRING_MUL_LID; SRING_MUL; SRING_MUL_ASSOC]);;

let RH_CLOCK_WINDOW_PROD_APPEND = prove
 (`!(r:R sring) (TT:A->R) l1 l2.
        (!x. TT x IN sring_carrier r)
        ==> ITLIST (sring_mul r) (MAP TT (APPEND l1 l2)) (sring_1 r) =
            sring_mul r (ITLIST (sring_mul r) (MAP TT l1) (sring_1 r))
                        (ITLIST (sring_mul r) (MAP TT l2) (sring_1 r))`,
  ASM_SMT_TAC[MAP_APPEND; ITLIST_APPEND; RH_CLOCK_WINDOW_PROD_ITLIST]);;

let RH_CLOCK_WINDOW_PROD_COMM = prove
 (`!(r:R sring) (TT:A->R) l c.
        (!x. TT x IN sring_carrier r) /\ c IN sring_carrier r /\
        (!y. sring_mul r c (TT y) = sring_mul r (TT y) c)
        ==> sring_mul r c (ITLIST (sring_mul r) (MAP TT l) (sring_1 r)) =
            sring_mul r (ITLIST (sring_mul r) (MAP TT l) (sring_1 r)) c`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[MAP; ITLIST; SRING_MUL_RID; RH_CLOCK_WINDOW_PROD_ITLIST; SRING_MUL_ASSOC]);;

let RH_CLOCK_WINDOW_PROD_PERM = prove
 (`!(r:R sring) (TT:A->R) l l'.
        (!x. TT x IN sring_carrier r) /\
        (!x y. sring_mul r (TT x) (TT y) = sring_mul r (TT y) (TT x)) /\
        (!x. LENGTH (FILTER (\y. y = x) l) = LENGTH (FILTER (\y. y = x) l'))
        ==> ITLIST (sring_mul r) (MAP TT l) (sring_1 r) =
            ITLIST (sring_mul r) (MAP TT l') (sring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `l':A list = []` SUBST1_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_WINDOW_COUNT_ZERO THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[RH_CLOCK_WINDOW_COUNT_CLAUSES];
      REWRITE_TAC[]];
    POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `l':A list` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cnt"))) THEN
    SUBGOAL_THEN `MEM (h:A) l'` MP_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_WINDOW_COUNT_MEM THEN
      USE_THEN "cnt" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[RH_CLOCK_WINDOW_COUNT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_CLOCK_WINDOW_LIST_SPLIT) THEN
    DISCH_THEN(X_CHOOSE_THEN `A:A list` (X_CHOOSE_THEN `B:A list`
      SUBST_ALL_TAC)) THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `APPEND (A:A list) B`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN
      USE_THEN "cnt" (MP_TAC o SPEC `y:A`) THEN
      REWRITE_TAC[RH_CLOCK_WINDOW_COUNT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[MAP; ITLIST; RH_CLOCK_WINDOW_PROD_APPEND; RH_CLOCK_WINDOW_PROD_ITLIST;
      RH_CLOCK_WINDOW_PROD_COMM]]);;

let RH_CLOCK_WINDOW_MSET_MAP_SUPERSET = prove
 (`!(sg:B->A) (u:B->num) S y.
        FINITE S /\ {z | ~(u z = 0)} SUBSET S
        ==> rh_clock_window_mset_map sg u y = nsum {z | z IN S /\ sg z = y} u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_window_mset_map] THEN
  ASM_SMT_TAC[NSUM_SUPERSET]);;

let RH_CLOCK_WINDOW_MSET_MAP_CONS = prove
 (`!(sg:B->A) x s.
        rh_clock_window_multiset s
        ==> rh_clock_window_mset_map sg (rh_clock_window_mset_cons x s) =
            rh_clock_window_mset_cons (sg x) (rh_clock_window_mset_map sg s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_multiset] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
  SUBGOAL_THEN `FINITE ((x:B) INSERT {z | ~(s z = 0)}) /\
                x IN x INSERT {z | ~(s z = 0)}` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT]; ALL_TAC] THEN
  ABBREV_TAC `S = (x:B) INSERT {z | ~(s z = 0)}` THEN
  MP_TAC(ISPECL [`sg:B->A`; `rh_clock_window_mset_cons (x:B) s`;
                 `S:B->bool`; `y:A`] RH_CLOCK_WINDOW_MSET_MAP_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; rh_clock_window_mset_cons] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_clock_window_mset_cons] THEN
  MP_TAC(ISPECL [`sg:B->A`; `s:B->num`; `S:B->bool`; `y:A`]
    RH_CLOCK_WINDOW_MSET_MAP_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(\z:B. if z = x then s z + 1 else s z) = (\z. s z + (if z = x then 1 else 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; FINITE_RESTRICT; NSUM_DELTA; IN_ELIM_THM] THEN
  ASM_CASES_TAC `y = (sg:B->A) x` THEN ASM_SIMP_TAC[ADD_CLAUSES]);;

let RH_CLOCK_WINDOW_MSET_MAP_EMPTY = prove
 (`(!sg:B->A. rh_clock_window_mset_map sg rh_clock_window_mset_empty =
              rh_clock_window_mset_empty) /\
   (!(sg:B->A) s.
        rh_clock_window_multiset s
        ==> (rh_clock_window_mset_map sg s = rh_clock_window_mset_empty <=>
             s = rh_clock_window_mset_empty))`,
  CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_window_mset_map; rh_clock_window_mset_empty;
                EMPTY_GSPEC; NSUM_CLAUSES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_multiset] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[rh_clock_window_mset_map; rh_clock_window_mset_empty; EMPTY_GSPEC;
      NSUM_CLAUSES]] THEN
  REWRITE_TAC[FUN_EQ_THM; rh_clock_window_mset_empty] THEN
  DISCH_TAC THEN X_GEN_TAC `z:B` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(sg:B->A) z`) THEN
  REWRITE_TAC[rh_clock_window_mset_map] THEN
  ASM_SMT_TAC[NSUM_DELETE; FINITE_SUBSET]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_OF_COEFF = prove
 (`!(p:(A->num)->R) s.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_of_coeff p) =
            p s`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_of_coeff]);;

let RH_CLOCK_WINDOW_SERIES_OF_COEFF = prove
 (`!(r:R sring) (p:(A->num)->R).
        (!s. rh_clock_window_multiset s ==> p s IN sring_carrier r)
        ==> rh_clock_window_series_of_coeff p IN
            rh_clock_window_series_carrier r`,
  SIMP_TAC[rh_clock_window_series_of_coeff; rh_clock_window_series_carrier;
           IN_ELIM_THM]);;

let RH_CLOCK_WINDOW_SERIES_EXT = prove
 (`!(r:R sring) (f:(A->num)->R) g.
        f IN rh_clock_window_series_carrier r /\
        g IN rh_clock_window_series_carrier r /\
        (!s. rh_clock_window_multiset s
             ==> rh_clock_window_series_coeff s f =
                 rh_clock_window_series_coeff s g)
        ==> f = g`,
  REWRITE_TAC[rh_clock_window_series_carrier; rh_clock_window_series_coeff;
              IN_ELIM_THM; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let RH_CLOCK_WINDOW_SERIES_CLOSED = prove
 (`!(r:R sring).
        (!(x:A) f. f IN rh_clock_window_series_carrier r
                   ==> rh_clock_window_series_d x f IN
                       rh_clock_window_series_carrier r) /\
        (!a. a IN sring_carrier r
             ==> (rh_clock_window_series_const r a:(A->num)->R) IN
                 rh_clock_window_series_carrier r) /\
        (!(sg:B->A) f. f IN rh_clock_window_series_carrier r
                       ==> rh_clock_window_series_pull sg f IN
                           rh_clock_window_series_carrier r) /\
        (!TT:A->R. (!x. TT x IN sring_carrier r)
                   ==> rh_clock_window_series_expo r TT IN
                       rh_clock_window_series_carrier r)`,
  GEN_TAC THEN
  REWRITE_TAC[rh_clock_window_series_carrier; IN_ELIM_THM;
              rh_clock_window_series_d; rh_clock_window_series_const;
              rh_clock_window_series_pull; rh_clock_window_series_expo] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; SRING_0; RH_CLOCK_WINDOW_PROD_ITLIST; SRING_1]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SERIES_COEFF_MUL = prove
 (`!(r:R sring) (s:A->num) f g.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_mul r f g) =
            sring_sum r {t | rh_clock_window_mset_le t s}
              (\t. sring_mul r
                     (sring_of_num r (rh_clock_window_mset_choose s t))
                     (sring_mul r (rh_clock_window_series_coeff t f)
                        (rh_clock_window_series_coeff
                           (rh_clock_window_mset_sub s t) g)))`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_mul]);;

let RH_CLOCK_WINDOW_SERIES_OPS_IN = prove
 (`!(r:R sring) (f:(A->num)->R) g.
        (rh_clock_window_series_zero r:(A->num)->R) IN
        rh_clock_window_series_carrier r /\
        (rh_clock_window_series_one r:(A->num)->R) IN
        rh_clock_window_series_carrier r /\
        rh_clock_window_series_mul r f g IN rh_clock_window_series_carrier r /\
        (f IN rh_clock_window_series_carrier r
         ==> rh_clock_window_series_neg r f IN rh_clock_window_series_carrier r) /\
        (f IN rh_clock_window_series_carrier r /\
         g IN rh_clock_window_series_carrier r
         ==> rh_clock_window_series_add r f g IN
             rh_clock_window_series_carrier r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_window_series_carrier; IN_ELIM_THM;
              rh_clock_window_series_zero; rh_clock_window_series_one;
              rh_clock_window_series_const; rh_clock_window_series_mul;
              rh_clock_window_series_neg; rh_clock_window_series_add] THEN
  ASM_SMT_TAC[SRING_0; SRING_1; SRING_SUM; SRING_NEG; SRING_ADD]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_MUL_EMPTY = prove
 (`!(r:R sring) (f:(A->num)->R) g.
        f IN rh_clock_window_series_carrier r /\
        g IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_coeff rh_clock_window_mset_empty
              (rh_clock_window_series_mul r f g) =
            sring_mul r
              (rh_clock_window_series_coeff rh_clock_window_mset_empty f)
              (rh_clock_window_series_coeff rh_clock_window_mset_empty g)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_MSET_FACTS; SING_GSPEC; SRING_SUM_SING; rh_clock_window_mset_choose;
    rh_clock_window_mset_empty; EMPTY_GSPEC; NPRODUCT_CLAUSES; SRING_OF_NUM_1] THEN
  ASM_SMT_TAC[rh_clock_window_mset_empty; rh_clock_window_series_coeff; RH_CLOCK_WINDOW_SERIES_IN;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; SRING_MUL_LID; SRING_MUL]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_D = prove
 (`!(x:A) (s:A->num) (f:(A->num)->R).
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_d x f) =
            rh_clock_window_series_coeff (rh_clock_window_mset_cons x s) f`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_d]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_CONST = prove
 (`!(r:R sring) (s:A->num) a.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_const r a) =
            if s = rh_clock_window_mset_empty then a else sring_0 r`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_const]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_ONE = prove
 (`!(r:R sring) (s:A->num).
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_one r) =
            if s = rh_clock_window_mset_empty then sring_1 r else sring_0 r`,
  SIMP_TAC[rh_clock_window_series_one; RH_CLOCK_WINDOW_SERIES_COEFF_CONST]);;

let RH_CLOCK_WINDOW_MSET_CHOOSE_EMPTY_REFL = prove
 (`!s:A->num. rh_clock_window_mset_choose s rh_clock_window_mset_empty = 1 /\
              rh_clock_window_mset_choose s s = 1`,
  REWRITE_TAC[rh_clock_window_mset_choose; rh_clock_window_mset_empty] THEN
  ASM_SMT_TAC[NPRODUCT_EQ_1; binom; BINOM_REFL]);;

let RH_CLOCK_WINDOW_MSET_SUB_EQ_EMPTY = prove
 (`!s t:A->num. rh_clock_window_mset_le t s
                ==> (rh_clock_window_mset_sub s t = rh_clock_window_mset_empty <=>
                     t = s)`,
  ASM_SMT_TAC[rh_clock_window_mset_le; rh_clock_window_mset_sub; rh_clock_window_mset_empty;
    FUN_EQ_THM]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_CONST_MUL = prove
 (`!(r:R sring) (s:A->num) a f.
        rh_clock_window_multiset s /\ a IN sring_carrier r /\
        f IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_coeff s
              (rh_clock_window_series_mul r
                 (rh_clock_window_series_const r a) f) =
            sring_mul r a (rh_clock_window_series_coeff s f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL] THEN
  TRANS_TAC EQ_TRANS
   `sring_sum (r:R sring) {t | rh_clock_window_mset_le t s}
      (\t:A->num. if t = rh_clock_window_mset_empty
                  then sring_mul r a
                         (rh_clock_window_series_coeff s (f:(A->num)->R))
                  else sring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SRING_SUM_EQ THEN ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_LE_MULTISET;
     RH_CLOCK_WINDOW_SERIES_COEFF_CONST; rh_clock_window_series_coeff; RH_CLOCK_WINDOW_SERIES_IN;
     RH_CLOCK_WINDOW_MSET_CHOOSE_EMPTY_REFL; SRING_OF_NUM_1; RH_CLOCK_WINDOW_MSET_FACTS;
     SRING_MUL_LID; SRING_MUL; SRING_MUL_LZERO; SRING_MUL_RZERO; SRING_OF_NUM];
    REWRITE_TAC[SRING_SUM_DELTA; IN_ELIM_THM; RH_CLOCK_WINDOW_MSET_FACTS] THEN
    ASM_SMT_TAC[rh_clock_window_series_coeff; RH_CLOCK_WINDOW_SERIES_IN; SRING_MUL]]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_MUL_CONST = prove
 (`!(r:R sring) (s:A->num) f a.
        rh_clock_window_multiset s /\ a IN sring_carrier r /\
        f IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_coeff s
              (rh_clock_window_series_mul r f
                 (rh_clock_window_series_const r a)) =
            sring_mul r (rh_clock_window_series_coeff s f) a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL] THEN
  TRANS_TAC EQ_TRANS
   `sring_sum (r:R sring) {t | rh_clock_window_mset_le t s}
      (\t:A->num. if t = s
                  then sring_mul r
                         (rh_clock_window_series_coeff s (f:(A->num)->R)) a
                  else sring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_WINDOW_MSET_LE_MULTISET; RH_CLOCK_WINDOW_SERIES_COEFF_CONST;
     RH_CLOCK_WINDOW_MSET_SUB_EQ_EMPTY; rh_clock_window_series_coeff; RH_CLOCK_WINDOW_SERIES_IN;
     RH_CLOCK_WINDOW_MSET_CHOOSE_EMPTY_REFL; SRING_OF_NUM_1; SRING_MUL_LID; SRING_MUL;
     SRING_MUL_RZERO; SRING_OF_NUM];
    REWRITE_TAC[SRING_SUM_DELTA; IN_ELIM_THM; RH_CLOCK_WINDOW_MSET_FACTS] THEN
    ASM_SMT_TAC[rh_clock_window_series_coeff; RH_CLOCK_WINDOW_SERIES_IN; SRING_MUL]]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_PULL = prove
 (`!(sg:B->A) (s:B->num) (f:(A->num)->R).
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_pull sg f) =
            rh_clock_window_series_coeff (rh_clock_window_mset_map sg s) f`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_pull]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_EXPO = prove
 (`!(r:R sring) (s:A->num) TT.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_expo r TT) =
            ITLIST (sring_mul r) (MAP TT (rh_clock_window_mset_to_list s))
                   (sring_1 r)`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_expo]);;

(* ------------------------------------------------------------------------- *)
(* Derivations, constants, pull back and the exponential.                    *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SERIES_D_MUL = prove
 (`!(r:R sring) (x:A) f g.
        f IN rh_clock_window_series_carrier r /\
        g IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_d x (rh_clock_window_series_mul r f g) =
            rh_clock_window_series_add r
              (rh_clock_window_series_mul r (rh_clock_window_series_d x f) g)
              (rh_clock_window_series_mul r f (rh_clock_window_series_d x g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:A->num` THEN
  REWRITE_TAC[rh_clock_window_series_d; rh_clock_window_series_add] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_clock_window_multiset (rh_clock_window_mset_cons (x:A) s)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_series_mul] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!t. rh_clock_window_mset_le t s
                   ==> rh_clock_window_multiset (t:A->num) /\
                       rh_clock_window_multiset (rh_clock_window_mset_sub s t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_CLOCK_WINDOW_MSET_LE_MULTISET]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. rh_clock_window_mset_le t (rh_clock_window_mset_cons x s)
                   ==> rh_clock_window_multiset (t:A->num) /\
                       rh_clock_window_multiset
                         (rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_CLOCK_WINDOW_MSET_LE_MULTISET]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:A->num. rh_clock_window_multiset u
                   ==> (f:(A->num)->R) u IN sring_carrier r /\
                       (g:(A->num)->R) u IN sring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_CLOCK_WINDOW_SERIES_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:A->num. rh_clock_window_multiset u
                   ==> rh_clock_window_multiset (rh_clock_window_mset_cons x u)`
  ASSUME_TAC THENL [MESON_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {t:A->num | rh_clock_window_mset_le t s} /\
                FINITE {t:A->num | rh_clock_window_mset_le t
                                     (rh_clock_window_mset_cons x s)}`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RH_CLOCK_WINDOW_MSET_FINITE_LE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `sring_add r
     (sring_sum r {t | rh_clock_window_mset_le t s}
        (\t. sring_mul r (sring_of_num r (rh_clock_window_mset_choose s t))
               (sring_mul r ((f:(A->num)->R) (rh_clock_window_mset_cons x t))
                            ((g:(A->num)->R) (rh_clock_window_mset_sub s t)))))
     (sring_sum r {t | rh_clock_window_mset_le t s}
        (\t. sring_mul r (sring_of_num r (rh_clock_window_mset_choose s t))
               (sring_mul r (f t)
                  (g (rh_clock_window_mset_cons x (rh_clock_window_mset_sub s t))))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    BINOP_TAC THEN ASM_SMT_TAC[SRING_SUM_EQ]] THEN
  SUBGOAL_THEN `!t. rh_clock_window_mset_le t (rh_clock_window_mset_cons x s)
                   ==> (f:(A->num)->R) t IN sring_carrier r /\
                       (g:(A->num)->R) (rh_clock_window_mset_sub
                                         (rh_clock_window_mset_cons x s) t)
                       IN sring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sring_add r
      (sring_sum r {t | rh_clock_window_mset_le t (rh_clock_window_mset_cons x s)}
        (\t. sring_mul r (sring_of_num r (if rh_clock_window_mset_le t s
                                         then rh_clock_window_mset_choose s t
                                         else 0))
               (sring_mul r ((f:(A->num)->R) t)
                  ((g:(A->num)->R)
                     (rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) t)))))
      (sring_sum r {t | rh_clock_window_mset_le t (rh_clock_window_mset_cons x s)}
        (\t. sring_mul r (sring_of_num r (if (t:A->num) x = 0 then 0
                    else rh_clock_window_mset_choose s
                           (\y. if y = x then t y - 1 else t y)))
               (sring_mul r (f t)
                  (g (rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) t)))))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) SRING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; SRING_MUL; SRING_OF_NUM]; ALL_TAC] THEN
    ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_WINDOW_CHOOSE_PASCAL; SRING_OF_NUM_ADD;
      SRING_ADD_RDISTRIB; SRING_OF_NUM; SRING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!a b c d. a = d /\ b = c /\ sring_add (r:R sring) d c = sring_add r c d
              ==> sring_add r a b = sring_add r c d`) THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
   `sring_sum r {t | rh_clock_window_mset_le t s}
     (\t. sring_mul r (sring_of_num r (if rh_clock_window_mset_le t s
                                       then rh_clock_window_mset_choose s t
                                       else 0))
            (sring_mul r ((f:(A->num)->R) t)
               ((g:(A->num)->R)
                  (rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) t))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SRING_SUM_SUPERSET; RH_CLOCK_WINDOW_MSET_FACTS; SRING_OF_NUM_0; SRING_MUL_LZERO;
     SRING_MUL];
    ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_WINDOW_MSET_FACTS]];
    TRANS_TAC EQ_TRANS
   `sring_sum r (IMAGE (rh_clock_window_mset_cons x) {t | rh_clock_window_mset_le t s})
     (\t. sring_mul r (sring_of_num r (if (t:A->num) x = 0 then 0
                    else rh_clock_window_mset_choose s
                           (\y. if y = x then t y - 1 else t y)))
            (sring_mul r ((f:(A->num)->R) t)
               ((g:(A->num)->R)
                  (rh_clock_window_mset_sub (rh_clock_window_mset_cons x s) t))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SRING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[el 3 (CONJUNCTS RH_CLOCK_WINDOW_MSET_FACTS)];
      X_GEN_TAC `t:A->num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nin")) THEN
      ASM_CASES_TAC `(t:A->num) x = 0` THENL
       [ASM_SMT_TAC[SRING_OF_NUM_0; SRING_MUL_LZERO; SRING_MUL];
        REMOVE_THEN "nin" (MP_TAC o
          SPEC `\y. if y = x then (t:A->num) y - 1 else t y` o
          REWRITE_RULE[NOT_EXISTS_THM]) THEN
        MP_TAC(SPECL [`x:A`; `t:A->num`]
          (el 6 (CONJUNCTS RH_CLOCK_WINDOW_MSET_FACTS))) THEN
        ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_FACTS]]];
    ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SRING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[el 5 (CONJUNCTS RH_CLOCK_WINDOW_MSET_FACTS)] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `t:A->num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_MSET_DEC_CONS;
              el 2 (CONJUNCTS RH_CLOCK_WINDOW_MSET_FACTS)];
    MATCH_MP_TAC SRING_ADD_SYM THEN REWRITE_TAC[SRING_SUM]]);;

let RH_CLOCK_WINDOW_SERIES_PULL_ONE = prove
 (`!(r:R sring) (sg:B->A).
        rh_clock_window_series_pull sg (rh_clock_window_series_one r) =
        rh_clock_window_series_one r`,
  ASM_SMT_TAC[FUN_EQ_THM; rh_clock_window_series_pull; rh_clock_window_series_one;
    rh_clock_window_series_const; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_MSET_MAP_EMPTY]);;

let RH_CLOCK_WINDOW_SERIES_D_PULL_LEMMA = prove
 (`!(sg:B->A) x (f:(A->num)->R).
        rh_clock_window_series_d x (rh_clock_window_series_pull sg f) =
        rh_clock_window_series_pull sg (rh_clock_window_series_d (sg x) f)`,
  ASM_SMT_TAC[FUN_EQ_THM; rh_clock_window_series_d; rh_clock_window_series_pull;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_MSET_MAP_CONS]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_ADD = prove
 (`!(r:R sring) (s:A->num) f g.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_add r f g) =
            sring_add r (rh_clock_window_series_coeff s f)
                        (rh_clock_window_series_coeff s g)`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_add]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_IN = prove
 (`!(r:R sring) (s:A->num) f.
        rh_clock_window_multiset s /\ f IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_coeff s f IN sring_carrier r`,
  SIMP_TAC[rh_clock_window_series_coeff; RH_CLOCK_WINDOW_SERIES_IN]);;

let RH_CLOCK_WINDOW_SERIES_PULL_MUL = prove
 (`!(r:R sring) (sg:B->A) f g.
        f IN rh_clock_window_series_carrier r /\
        g IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_pull sg (rh_clock_window_series_mul r f g) =
            rh_clock_window_series_mul r (rh_clock_window_series_pull sg f)
                                         (rh_clock_window_series_pull sg g)`,
  SUBGOAL_THEN
   `!(r:R sring) (sg:B->A) (s:B->num). rh_clock_window_multiset s
        ==> !f g. f IN rh_clock_window_series_carrier r /\
                  g IN rh_clock_window_series_carrier r
                  ==> rh_clock_window_series_coeff s
                        (rh_clock_window_series_pull sg
                           (rh_clock_window_series_mul r f g)) =
                      rh_clock_window_series_coeff s
                        (rh_clock_window_series_mul r
                           (rh_clock_window_series_pull sg f)
                           (rh_clock_window_series_pull sg g))`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_MSET_INDUCT THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL_EMPTY; RH_CLOCK_WINDOW_SERIES_CLOSED;
      RH_CLOCK_WINDOW_SERIES_COEFF_PULL; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
      RH_CLOCK_WINDOW_MSET_MAP_EMPTY; RH_CLOCK_WINDOW_SERIES_COEFF_D;
      RH_CLOCK_WINDOW_SERIES_D_PULL_LEMMA; RH_CLOCK_WINDOW_SERIES_D_MUL;
      RH_CLOCK_WINDOW_SERIES_COEFF_ADD];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
    EXISTS_TAC `r:R sring` THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN; RH_CLOCK_WINDOW_SERIES_CLOSED]]);;

let RH_CLOCK_WINDOW_MSET_TO_LIST_EMPTY = prove
 (`rh_clock_window_mset_to_list (rh_clock_window_mset_empty:A->num) = []`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_COUNT_ZERO; RH_CLOCK_WINDOW_MSET_TO_LIST;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; rh_clock_window_mset_empty]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY = prove
 (`!(r:R sring) (TT:A->R).
        rh_clock_window_series_coeff rh_clock_window_mset_empty
          (rh_clock_window_series_expo r TT) = sring_1 r`,
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_EXPO; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
           RH_CLOCK_WINDOW_MSET_TO_LIST_EMPTY; MAP; ITLIST]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_CONS_LEMMA = prove
 (`!(r:R sring) (TT:A->R) x s.
        (!x. TT x IN sring_carrier r) /\
        (!x y. sring_mul r (TT x) (TT y) = sring_mul r (TT y) (TT x)) /\
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff (rh_clock_window_mset_cons x s)
              (rh_clock_window_series_expo r TT) =
            sring_mul r (TT x)
              (rh_clock_window_series_coeff s
                 (rh_clock_window_series_expo r TT))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_EXPO; RH_CLOCK_WINDOW_MULTISET_CLAUSES] THEN
  TRANS_TAC EQ_TRANS
   `ITLIST (sring_mul r) (MAP (TT:A->R) (CONS x (rh_clock_window_mset_to_list s)))
           (sring_1 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_PROD_PERM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_MSET_TO_LIST; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
                 RH_CLOCK_WINDOW_COUNT_CLAUSES] THEN
    REWRITE_TAC[rh_clock_window_mset_cons] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[MAP; ITLIST]]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_CONS_PRIME_LEMMA = prove
 (`!(r:R sring) (TT:A->R) x s.
        (!x. TT x IN sring_carrier r) /\
        (!x y. sring_mul r (TT x) (TT y) = sring_mul r (TT y) (TT x)) /\
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff (rh_clock_window_mset_cons x s)
              (rh_clock_window_series_expo r TT) =
            sring_mul r
              (rh_clock_window_series_coeff s
                 (rh_clock_window_series_expo r TT))
              (TT x)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_CONS_LEMMA; RH_CLOCK_WINDOW_SERIES_COEFF_EXPO;
    RH_CLOCK_WINDOW_PROD_COMM]);;

let RH_CLOCK_WINDOW_SERIES_D_EXPO = prove
 (`!(r:R sring) (TT:A->R) x.
        (!x. TT x IN sring_carrier r) /\
        (!x y. sring_mul r (TT x) (TT y) = sring_mul r (TT y) (TT x))
        ==> rh_clock_window_series_d x (rh_clock_window_series_expo r TT) =
            rh_clock_window_series_mul r (rh_clock_window_series_expo r TT)
              (rh_clock_window_series_const r (TT x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
  EXISTS_TAC `r:R sring` THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_CLOSED; RH_CLOCK_WINDOW_SERIES_OPS_IN;
    RH_CLOCK_WINDOW_SERIES_COEFF_D; RH_CLOCK_WINDOW_SERIES_COEFF_MUL_CONST;
    RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_CONS_PRIME_LEMMA]);;

let RH_CLOCK_WINDOW_SERIES_D_EXPO_PRIME = prove
 (`!(r:R sring) (TT:A->R) x.
        (!x. TT x IN sring_carrier r) /\
        (!x y. sring_mul r (TT x) (TT y) = sring_mul r (TT y) (TT x))
        ==> rh_clock_window_series_d x (rh_clock_window_series_expo r TT) =
            rh_clock_window_series_mul r (rh_clock_window_series_const r (TT x))
              (rh_clock_window_series_expo r TT)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
  EXISTS_TAC `r:R sring` THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_CLOSED; RH_CLOCK_WINDOW_SERIES_OPS_IN;
    RH_CLOCK_WINDOW_SERIES_COEFF_D; RH_CLOCK_WINDOW_SERIES_COEFF_CONST_MUL;
    RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_CONS_LEMMA]);;

let RH_CLOCK_WINDOW_SERIES_PULL_EXPO = prove
 (`!(r:R sring) (TT:A->R) (sg:B->A).
        (!x. TT x IN sring_carrier r) /\
        (!x y. sring_mul r (TT x) (TT y) = sring_mul r (TT y) (TT x))
        ==> rh_clock_window_series_pull sg (rh_clock_window_series_expo r TT) =
            rh_clock_window_series_expo r (TT o sg)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
  EXISTS_TAC `r:R sring` THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_CLOSED; o_THM] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_MSET_INDUCT THEN ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_PULL;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_MSET_MAP_EMPTY;
    RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_EMPTY; RH_CLOCK_WINDOW_MSET_MAP_CONS;
    RH_CLOCK_WINDOW_SERIES_COEFF_EXPO_CONS_LEMMA; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Further lemmas: the empty coefficient of 1, and the multiset of a list.   *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SERIES_COEFF_ONE_EMPTY = prove
 (`!r:R sring.
        rh_clock_window_series_coeff (rh_clock_window_mset_empty:A->num)
          (rh_clock_window_series_one r) = sring_1 r`,
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ONE;
           RH_CLOCK_WINDOW_MULTISET_CLAUSES]);;

let RH_CLOCK_WINDOW_MSET_OF_LIST = prove
 (`!l:A list. rh_clock_window_multiset (rh_clock_window_mset_of_list l)`,
  GEN_TAC THEN REWRITE_TAC[rh_clock_window_multiset; rh_clock_window_mset_of_list] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `set_of_list (l:A list)` THEN
  REWRITE_TAC[FINITE_SET_OF_LIST; SUBSET; IN_ELIM_THM; IN_SET_OF_LIST] THEN
  MESON_TAC[RH_CLOCK_WINDOW_COUNT_MEM]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the series ring.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SERIES_LDISTRIB = prove
 (`!(r:R sring) (f:(A->num)->R) g h.
        f IN rh_clock_window_series_carrier r /\
        g IN rh_clock_window_series_carrier r /\
        h IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_mul r f (rh_clock_window_series_add r g h) =
            rh_clock_window_series_add r (rh_clock_window_series_mul r f g)
                                         (rh_clock_window_series_mul r f h) /\
            rh_clock_window_series_mul r (rh_clock_window_series_add r g h) f =
            rh_clock_window_series_add r (rh_clock_window_series_mul r g f)
                                         (rh_clock_window_series_mul r h f)`,
  REPEAT STRIP_TAC THEN
  (MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
  X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ADD; RH_CLOCK_WINDOW_SERIES_COEFF_MUL] THEN
  SUBGOAL_THEN
   `!t:A->num. rh_clock_window_mset_le t s
       ==> !k:(A->num)->R. k IN rh_clock_window_series_carrier r
           ==> rh_clock_window_series_coeff t k IN sring_carrier r /\
               rh_clock_window_series_coeff (rh_clock_window_mset_sub s t) k IN
               sring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_LE_MULTISET;
                  RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (rand o rand) SRING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; SRING_MUL; SRING_OF_NUM; RH_CLOCK_WINDOW_MSET_FINITE_LE];
      ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `t:A->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ADD; RH_CLOCK_WINDOW_MSET_LE_MULTISET;
    GSYM SRING_ADD_LDISTRIB; SRING_OF_NUM; SRING_MUL] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[SRING_ADD_RDISTRIB]));;

let RH_CLOCK_WINDOW_SERIES_MUL_ASSOC = prove
 (`!(r:R sring) (f:(A->num)->R) g h.
        f IN rh_clock_window_series_carrier r /\
        g IN rh_clock_window_series_carrier r /\
        h IN rh_clock_window_series_carrier r
        ==> rh_clock_window_series_mul r (rh_clock_window_series_mul r f g) h =
            rh_clock_window_series_mul r f (rh_clock_window_series_mul r g h)`,
  SUBGOAL_THEN
   `!(r:R sring) (s:A->num). rh_clock_window_multiset s
        ==> !f g h. f IN rh_clock_window_series_carrier r /\
                    g IN rh_clock_window_series_carrier r /\
                    h IN rh_clock_window_series_carrier r
                    ==> rh_clock_window_series_coeff s
                          (rh_clock_window_series_mul r
                             (rh_clock_window_series_mul r f g) h) =
                        rh_clock_window_series_coeff s
                          (rh_clock_window_series_mul r f
                             (rh_clock_window_series_mul r g h))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_MSET_INDUCT THEN
   ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_MUL_EMPTY; RH_CLOCK_WINDOW_SERIES_OPS_IN;
     SRING_MUL_ASSOC; RH_CLOCK_WINDOW_SERIES_COEFF_IN; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
     RH_CLOCK_WINDOW_SERIES_COEFF_D; RH_CLOCK_WINDOW_SERIES_CLOSED; RH_CLOCK_WINDOW_SERIES_D_MUL;
     RH_CLOCK_WINDOW_SERIES_LDISTRIB; RH_CLOCK_WINDOW_SERIES_COEFF_ADD; SRING_ADD_ASSOC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN
    EXISTS_TAC `r:R sring` THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN]]);;

let RH_CLOCK_WINDOW_SERIES_COEFF_NEG_ZERO = prove
 (`!(r:R sring) (s:A->num) f.
        rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_series_neg r f) =
            sring_neg r (rh_clock_window_series_coeff s f) /\
            rh_clock_window_series_coeff s
              (rh_clock_window_series_zero r:(A->num)->R) = sring_0 r`,
  SIMP_TAC[rh_clock_window_series_coeff; rh_clock_window_series_neg;
           rh_clock_window_series_zero]);;

let RH_CLOCK_WINDOW_SERIES = prove
 (`!r:R sring.
        sring_carrier(rh_clock_window_series r:((A->num)->R)sring) =
        rh_clock_window_series_carrier r /\
        sring_0(rh_clock_window_series r:((A->num)->R)sring) =
        rh_clock_window_series_zero r /\
        sring_1(rh_clock_window_series r:((A->num)->R)sring) =
        rh_clock_window_series_one r /\
        sring_neg(rh_clock_window_series r:((A->num)->R)sring) =
        rh_clock_window_series_neg r /\
        sring_add(rh_clock_window_series r:((A->num)->R)sring) =
        rh_clock_window_series_add r /\
        sring_mul(rh_clock_window_series r:((A->num)->R)sring) =
        rh_clock_window_series_mul r`,
  GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl rh_clock_window_series)))))
   (CONJUNCT2 sring_tybij)))) THEN
  REWRITE_TAC[GSYM rh_clock_window_series] THEN ANTS_TAC THENL
   [ALL_TAC;
    SIMP_TAC[sring_carrier; sring_0; sring_1; sring_neg; sring_add;
             sring_mul]] THEN
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [(MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
     X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ADD]) THEN
    MATCH_MP_TAC SRING_ADD_SYM THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    (MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
     X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ADD]) THEN
    MATCH_MP_TAC SRING_ADD_ASSOC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    (MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
     X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ADD;
                  RH_CLOCK_WINDOW_SERIES_COEFF_NEG_ZERO]) THEN
    MATCH_MP_TAC SRING_ADD_LZERO THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    (MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
     X_GEN_TAC `s:A->num` THEN DISCH_TAC THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_ADD;
                  RH_CLOCK_WINDOW_SERIES_COEFF_NEG_ZERO]) THEN
    MATCH_MP_TAC SRING_ADD_LNEG THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_MUL_ASSOC];
    (MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
     X_GEN_TAC `s:A->num` THEN DISCH_TAC) THEN ASM_SIMP_TAC[rh_clock_window_series_one;
       RH_CLOCK_WINDOW_SERIES_COEFF_CONST_MUL; SRING_1] THEN
    MATCH_MP_TAC SRING_MUL_LID THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    (MATCH_MP_TAC RH_CLOCK_WINDOW_SERIES_EXT THEN EXISTS_TAC `r:R sring` THEN
     ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_OPS_IN] THEN
     X_GEN_TAC `s:A->num` THEN DISCH_TAC) THEN ASM_SIMP_TAC[rh_clock_window_series_one;
       RH_CLOCK_WINDOW_SERIES_COEFF_MUL_CONST; SRING_1] THEN
    MATCH_MP_TAC SRING_MUL_RID THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_IN];
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_LDISTRIB];
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_LDISTRIB]]);;
