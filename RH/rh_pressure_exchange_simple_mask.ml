(* ========================================================================= *)
(* Simple masks (one affine pair per clause) and exact coverage. Every PL    *)
(* profile negative at zero is covered exactly on its positive part by       *)
(* finitely many simple masks with smaller or equal profiles                 *)
(* (RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER).                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Masks are those of RH/rh_pressure_mask_basic.ml (record rh_mask,       *)
(*    validity rh_mask_valid); pairs are real^(2,1)finite_sum and PL         *)
(*    functions the type pl.                                                 *)
(*  - Simple masks are the record type rh_pressure_exchange_simple_mask      *)
(*    with constructor rh_pressure_exchange_simple_mask_mk Ys hd rw and      *)
(*    accessors rh_pressure_exchange_simple_mask_y (a set of idx, as for     *)
(*    masks), _head and _row, and the validity predicate                     *)
(*    rh_pressure_exchange_simple_mask_valid (the set of rows is FINITE, and *)
(*    rh_pair_b of the head is less than rh_pair_b of each row).             *)
(*  - The mask of a simple mask sm is                                        *)
(*    rh_pressure_exchange_simple_mask_mask sm: the rows of sm, one head     *)
(*    facet (the singleton of ixunit), no side facets. Its profile is        *)
(*    rh_pressure_exchange_simple_mask_profile sm. The values of the head    *)
(*    and of the rows at P are rh_pair_eval of the pairs.                    *)
(*  - In RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER the index set is a finite    *)
(*    set s of idx (so that users can form sums and sigmas of index sets)    *)
(*    and the family of simple masks is a function on idx, valid on s; the   *)
(*    order of PL functions is rh_pl_le.                                     *)
(*  - The lemmas that need it assume the validity predicate.                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_basic.ml";;
needs "RH/rh_pressure_pl_cvx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Simple masks.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_pressure_exchange_simple_mask_INDUCT,
    rh_pressure_exchange_simple_mask_RECURSION = define_type
 "rh_pressure_exchange_simple_mask =
    rh_pressure_exchange_simple_mask_mk (idx->bool) (real^(2,1)finite_sum)
                                        (idx->real^(2,1)finite_sum)";;

let rh_pressure_exchange_simple_mask_y = define
 `rh_pressure_exchange_simple_mask_y
    (rh_pressure_exchange_simple_mask_mk ys hd rw) = ys`;;

let rh_pressure_exchange_simple_mask_head = define
 `rh_pressure_exchange_simple_mask_head
    (rh_pressure_exchange_simple_mask_mk ys hd rw) = hd`;;

let rh_pressure_exchange_simple_mask_row = define
 `rh_pressure_exchange_simple_mask_row
    (rh_pressure_exchange_simple_mask_mk ys hd rw) = rw`;;

let rh_pressure_exchange_simple_mask_valid = new_definition
 `rh_pressure_exchange_simple_mask_valid
    (sm:rh_pressure_exchange_simple_mask) <=>
    FINITE (rh_pressure_exchange_simple_mask_y sm) /\
    (!y. y IN rh_pressure_exchange_simple_mask_y sm
         ==> rh_pair_b (rh_pressure_exchange_simple_mask_head sm) <
             rh_pair_b (rh_pressure_exchange_simple_mask_row sm y))`;;

let rh_pressure_exchange_simple_mask_mask = new_definition
 `rh_pressure_exchange_simple_mask_mask
    (sm:rh_pressure_exchange_simple_mask) =
    RhMask (rh_pressure_exchange_simple_mask_y sm) {ixunit} (\y. {})
           (rh_pressure_exchange_simple_mask_row sm)
           (\i. rh_pressure_exchange_simple_mask_head sm)
           (\y j. rh_pressure_exchange_simple_mask_row sm y)`;;

let rh_pressure_exchange_simple_mask_profile = new_definition
 `rh_pressure_exchange_simple_mask_profile
    (sm:rh_pressure_exchange_simple_mask) =
    rh_mask_profile (rh_pressure_exchange_simple_mask_mask sm)`;;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID = prove
 (`!sm:rh_pressure_exchange_simple_mask.
        rh_pressure_exchange_simple_mask_valid sm
        ==> rh_mask_valid (rh_pressure_exchange_simple_mask_mask sm)`,
  SIMP_TAC[rh_pressure_exchange_simple_mask_valid; rh_mask_valid;
    rh_pressure_exchange_simple_mask_mask; rh_mask_y; rh_mask_i; rh_mask_j;
    rh_mask_row; rh_mask_head; FINITE_SING; FINITE_EMPTY;
    NOT_INSERT_EMPTY; NOT_IN_EMPTY]);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_HEAD_PROFILE = prove
 (`!sm:rh_pressure_exchange_simple_mask.
        rh_mask_head_profile (rh_pressure_exchange_simple_mask_mask sm) =
        rh_pair_pl (rh_pressure_exchange_simple_mask_head sm)`,
  ASM_SMT_TAC[RH_PL_EXT; rh_mask_head_profile; rh_pressure_exchange_simple_mask_mask;
    rh_mask_i; rh_mask_head; RH_PL_SUP_PRIME_APPLY; FINITE_SING; IMAGE_CLAUSES;
      SUP_SING]);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_SIDE_PROFILE = prove
 (`!(sm:rh_pressure_exchange_simple_mask) y.
        rh_mask_side_profile (rh_pressure_exchange_simple_mask_mask sm) y =
        rh_pair_pl (rh_pressure_exchange_simple_mask_row sm y)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[RH_PL_EXT; rh_mask_side_profile;
    rh_pressure_exchange_simple_mask_mask; rh_mask_j; RH_PL_SUP_PRIME_APPLY;
    RH_MASK_IXOPTION_LEMMA; FINITE_EMPTY; ixoption; IMAGE_CLAUSES; SUP_SING;
    RH_MASK_SIDE_FACET_NONE; rh_mask_row]);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_PROFILE_ZERO = prove
 (`!sm:rh_pressure_exchange_simple_mask.
        rh_pressure_exchange_simple_mask_valid sm
        ==> rh_pl_fun (rh_pressure_exchange_simple_mask_profile sm) (vec 0) =
            rh_pair_b (rh_pressure_exchange_simple_mask_head sm)`,
  ASM_SMT_TAC[rh_pressure_exchange_simple_mask_profile; RH_MASK_PROFILE_ZERO;
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID;
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_HEAD_PROFILE; RH_PAIR_PL_APPLY;
    RH_PAIR_APPLY_ZERO]);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_LE_PROFILE = prove
 (`!(sm:rh_pressure_exchange_simple_mask) (P:real^2) r.
        rh_pressure_exchange_simple_mask_valid sm
        ==> (r <= rh_pl_fun (rh_pressure_exchange_simple_mask_profile sm) P <=>
             r <= rh_pair_eval (rh_pressure_exchange_simple_mask_head sm) P /\
             !y. y IN rh_pressure_exchange_simple_mask_y sm
                 ==> r <= rh_pair_eval
                            (rh_pressure_exchange_simple_mask_row sm y) P)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_pressure_exchange_simple_mask_valid] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_pressure_exchange_simple_mask_profile; rh_mask_profile] THEN
  ASM_SMT_TAC[rh_pressure_exchange_simple_mask_mask; rh_mask_y;
    RH_MASK_IXOPTION_LEMMA; RH_PL_INF_PRIME_APPLY; RH_FIN_INF_EQ_INF_PRIME;
    RH_LE_FIN_INF_IFF; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME;
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_HEAD_PROFILE;
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_SIDE_PROFILE; RH_PAIR_PL_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Exact coverage.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_CODE = prove
 (`?(enc:real^(2,1)finite_sum->idx) dec. !p. dec (enc p) = p`,
  MATCH_ACCEPT_TAC RH_MASK_APPROX_PAIR_CODE);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_FACETS = prove
 (`!s:real^(2,1)finite_sum->bool.
        FINITE s /\ ~(s = {})
        ==> (!a P. a IN s
                   ==> rh_pair_eval a P <=
                       rh_pl_fun (rh_pl_finset_sup s rh_pair_pl) P) /\
            (!P. ?a. a IN s /\
                     rh_pair_eval a P =
                     rh_pl_fun (rh_pl_finset_sup s rh_pair_pl) P)`,
  ASM_SMT_TAC[RH_PL_SUP_PRIME_APPLY; RH_PAIR_PL_APPLY; SUP_FINITE; FINITE_IMAGE;
    IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER_LEMMA = prove
 (`!(enc:real^(2,1)finite_sum->idx) dec t a b0 (P:real^2) r.
        (!p. dec (enc p) = p) /\
        rh_pressure_exchange_simple_mask_valid
          (rh_pressure_exchange_simple_mask_mk (IMAGE enc t) (&2 % (a - b0))
             (\j. a - dec j))
        ==> (r <= rh_pl_fun (rh_pressure_exchange_simple_mask_profile
                    (rh_pressure_exchange_simple_mask_mk (IMAGE enc t)
                       (&2 % (a - b0)) (\j. a - dec j))) P <=>
             r <= &2 * (rh_pair_eval a P - rh_pair_eval b0 P) /\
             !b. b IN t ==> r <= rh_pair_eval a P - rh_pair_eval b P)`,
  ASM_SIMP_TAC[RH_PRESSURE_EXCHANGE_SIMPLE_MASK_LE_PROFILE;
    rh_pressure_exchange_simple_mask_head; rh_pressure_exchange_simple_mask_row;
    rh_pressure_exchange_simple_mask_y; FORALL_IN_IMAGE; RH_PAIR_SUB_APPLY;
    RH_PAIR_SMUL_APPLY]);;

let RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER = prove
 (`!f:pl.
        rh_pl_fun f (vec 0) < &0
        ==> ?(s:idx->bool) (sm:idx->rh_pressure_exchange_simple_mask).
                FINITE s /\
                (!i. i IN s ==> rh_pressure_exchange_simple_mask_valid (sm i)) /\
                (!i. i IN s
                     ==> rh_pl_le (rh_pressure_exchange_simple_mask_profile (sm i))
                                  f) /\
                (!P. &0 < rh_pl_fun f P
                     ==> ?i. i IN s /\
                             rh_pl_fun f P <=
                             rh_pl_fun (rh_pressure_exchange_simple_mask_profile
                                          (sm i)) P)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `enc:real^(2,1)finite_sum->idx`
    (X_CHOOSE_TAC `dec:idx->real^(2,1)finite_sum`)
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_CODE THEN
  MP_TAC(ISPEC `f:pl` RH_PL_EXISTS_CVX_SUB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; rh_pl_cvx] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `t:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC)
      SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `t:real^(2,1)finite_sum->bool`
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_FACETS) THEN
  MP_TAC(SPEC_ALL RH_PRESSURE_EXCHANGE_SIMPLE_MASK_FACETS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_PL_SUB_APPLY]) THEN REWRITE_TAC[RH_PL_SUB_APPLY] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b0:real^(2,1)finite_sum` STRIP_ASSUME_TAC o
    SPEC `vec 0:real^2`) THEN
  EXISTS_TAC `IMAGE (enc:real^(2,1)finite_sum->idx) s` THEN
  EXISTS_TAC `\i. rh_pressure_exchange_simple_mask_mk
                    (IMAGE (enc:real^(2,1)finite_sum->idx) t)
                    (&2 % ((dec:idx->real^(2,1)finite_sum) i - b0))
                    (\j. dec i - dec j)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!a. a IN s
        ==> rh_pressure_exchange_simple_mask_valid
             (rh_pressure_exchange_simple_mask_mk
               (IMAGE (enc:real^(2,1)finite_sum->idx) t) (&2 % (a - b0))
               (\j. a - dec j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:real^(2,1)finite_sum` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_pressure_exchange_simple_mask_valid;
      rh_pressure_exchange_simple_mask_y; rh_pressure_exchange_simple_mask_head;
      rh_pressure_exchange_simple_mask_row; FINITE_IMAGE; FORALL_IN_IMAGE;
      GSYM RH_PAIR_APPLY_ZERO; RH_PAIR_SMUL_APPLY; RH_PAIR_SUB_APPLY] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:real^(2,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_pl_le; RH_PL_SUB_APPLY] THEN X_GEN_TAC `P:real^2` THEN
    MP_TAC(ISPECL [`enc:real^(2,1)finite_sum->idx`;
                   `dec:idx->real^(2,1)finite_sum`;
                   `t:real^(2,1)finite_sum->bool`; `a:real^(2,1)finite_sum`;
                   `b0:real^(2,1)finite_sum`; `P:real^2`;
                   `rh_pl_fun (rh_pressure_exchange_simple_mask_profile
                      (rh_pressure_exchange_simple_mask_mk
                        (IMAGE (enc:real^(2,1)finite_sum->idx) t)
                        (&2 % (a - b0))
                        (\j. a - (dec:idx->real^(2,1)finite_sum) j)))
                      (P:real^2)`]
                  RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER_LEMMA) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:real^(2,1)finite_sum.
                    a IN s /\ rh_pair_eval a P = rh_pl_fun g P`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `a:real^(2,1)finite_sum` THEN
    ASM_SIMP_TAC[RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER_LEMMA] THEN
    ASM_SMT_TAC[]]);;
