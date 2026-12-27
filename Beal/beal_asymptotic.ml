(* ========================================================================= *)
(* Asymptotic quantities: families of reals modulo differences tending to 0  *)
(* along an ultrafilter u, an ordered real vector space in which every       *)
(* element between two constants is a constant; with the standard part and   *)
(* the arithmetic tactic.                                                    *)
(* Part 1 is the vocabulary; Part 2 the other theorems and the general       *)
(* tactic.                                                                   *)
(*                                                                           *)
(* Inputs: Tensor/lib_nets.ml and the real analysis of Multivariate, through *)
(* Beal/beal_prelude.ml; Beal/beal_lib_nets.ml (the convergence of an        *)
(* ultrafilter on a compact interval, for BEAL_ASYM_EXISTS_EQ_CONST);        *)
(* Beal/beal_asymptotic_support_extend.ml (a linear functional on a subspace *)
(* of the real functions extends to all functions; for BEAL_ASYM_ST_EXISTS). *)
(*                                                                           *)
(* Vocabulary:                                                               *)
(*   an asymptotic quantity x          x:I->real, a representative           *)
(*   the constant a                    \i. a                                 *)
(*   x + y, x - y, -x, c * x, sums     at the indices: \i. x i + y i,        *)
(*                                     \i. c * x i, \i. sum s (\j. x j i)    *)
(*   max x y, min x y, |x|             at the indices: \i. max (x i) (y i),  *)
(*                                     \i. abs (x i)                         *)
(*   x = y                             beal_asym_eq u x y                    *)
(*   x <= y                            beal_asym_le u x y                    *)
(*   x < y                             ~beal_asym_le u y x                   *)
(*   the standard part of x            beal_asym_st u x                      *)
(*   linear arithmetic                 BEAL_ASYM_ARITH_TAC ths (from the end *)
(*                                     of this file the general tactic       *)
(*                                     BEAL_ASYM_LINARITH_TAC),              *)
(*                                     BEAL_ASYM_ASM_ARITH_TAC ths, and      *)
(*                                     BEAL_ASYM_CANON_ARITH_TAC rw ths (for *)
(*                                     atoms with bound variables)           *)
(* The laws: a linear order: BEAL_ASYM_LE_REFL, _LE_TRANS, _LE_ANTISYM,      *)
(* _LE_TOTAL (x < y is the negation of y <= x); the order and addition:      *)
(* _LE_LADD; the order and the scalars: _LT_LMUL (and _LE_LMUL).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The asymptotic quantities are ALL functions I -> real modulo those that *)
(*   tend to 0 along u. No quotient type is made: an asymptotic quantity is  *)
(*   a representative, equality is the relation beal_asym_eq u, and every    *)
(*   constant with an asymptotic argument has a congruence theorem for       *)
(*   beal_asym_eq: here BEAL_ASYM_LE_CONG, _EQ_CONG, _ST_CONG, and for the   *)
(*   operations at the indices _LE_ADD2, _LE_LMUL, _EQ_LMUL,                 *)
(*   _LE_SUM, _EQ_SUM (the tactic proves the congruences of sums,            *)
(*   differences and numeral multiples by itself). u is a net with           *)
(*   lib_ultrafilter u (Tensor/lib_nets.ml).                                 *)
(* - The standard part is an arbitrary linear left inverse of the constants  *)
(*   (the limit on bounded elements, junk but linear on the others):         *)
(*   beal_asym_st u is chosen by @ among the functionals with exactly these  *)
(*   properties (BEAL_ASYM_ST; existence is BEAL_ASYM_ST_EXISTS: the limit   *)
(*   along u, a linear functional on the convergent families, is extended to *)
(*   all families by BEAL_ASYM_SUPPORT_LINEAR_EXTENSION).                    *)
(* - Strict inequalities: BEAL_ASYM_MK_LT turns ~beal_asym_le u y x into     *)
(*   an e > 0 with eventually x i + e < y i, and BEAL_ASYM_LT_ADD into       *)
(*   beal_asym_le u (\i. x i + e) y; the tactic does this by itself.         *)
(* - Linear arithmetic: BEAL_ASYM_LINARITH_TAC (description in Part 2).      *)
(* - In the statements of other files write max, min and abs of asymptotic   *)
(*   quantities at the indices: the tactic understands them.                 *)
(* - The hypothesis lib_ultrafilter u is omitted in the statements proved    *)
(*   here without it (they hold for every net): the laws of beal_asym_eq,    *)
(*   the congruences, BEAL_ASYM_LE_REFL, _LE_TRANS, _LE_LADD, _LE_LMUL,      *)
(*   _LT_LMUL, _MK_EQ, _EQ_CONST, _MK_CONGR, _PRE_EV,                        *)
(*   _MONOTONE_MK, _LE_OF_FORALL_LE_ADD_CONST,                               *)
(*   _EQ_OF_FORALL_ABS_SUB_LE_CONST.                                         *)
(* One theorem is a test of the tactic (BEAL_ASYM_TEST_SCALED).              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 83 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_nets.ml";;
needs "Beal/beal_asymptotic_support_extend.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_asym_le = new_definition
 `beal_asym_le (u:(I)net) (x:I->real) (y:I->real) <=>
    !e. &0 < e ==> eventually (\i. x i <= y i + e) u`;;

let beal_asym_eq = new_definition
 `beal_asym_eq (u:(I)net) (x:I->real) (y:I->real) <=>
    beal_asym_le u x y /\ beal_asym_le u y x`;;

(* The order is reflexive, transitive and total *)
let BEAL_ASYM_LE_REFL = prove
 (`!(u:(I)net) x. beal_asym_le u x x`,
  ASM_SMT_TAC[beal_asym_le; ALWAYS_EVENTUALLY]);;

let BEAL_ASYM_LE_TRANS = prove
 (`!(u:(I)net) x y z.
        beal_asym_le u x y /\ beal_asym_le u y z ==> beal_asym_le u x z`,
  REWRITE_TAC[beal_asym_le] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`)) THEN
  ASM_REWRITE_TAC[REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let BEAL_ASYM_LE_TOTAL = prove
 (`!(u:(I)net) x y.
        lib_ultrafilter u ==> beal_asym_le u x y \/ beal_asym_le u y x`,
  ASM_SMT_TAC[lib_ultrafilter; beal_asym_le; EVENTUALLY_MONO]);;

(* Equality with a constant is convergence *)
let BEAL_ASYM_EQ_CONST = prove
 (`!(u:(I)net) x a. beal_asym_eq u x (\i. a) <=> (x ---> a) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_asym_eq; beal_asym_le; tendsto_real] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`)) THEN
    ASM_REWRITE_TAC[REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

let BEAL_ASYM_MK_LT = prove
 (`!(u:(I)net) x y.
        lib_ultrafilter u
        ==> (~beal_asym_le u y x <=>
             ?e. &0 < e /\ eventually (\i. x i + e < y i) u)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_asym_le; NOT_FORALL_THM; NOT_IMP] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP LIB_ULTRAFILTER_EVENTUALLY_NOT th)]) THEN
  REWRITE_TAC[REAL_NOT_LE]);;

(* the strict order in the form that BEAL_ASYM_ARITH_TAC uses (from          *)
(* BEAL_ASYM_MK_LT)                                                          *)
let BEAL_ASYM_LT_ADD = prove
 (`!(u:(I)net) x y.
        lib_ultrafilter u
        ==> (~beal_asym_le u y x <=>
             ?e. &0 < e /\ beal_asym_le u (\i. x i + e) y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_ASYM_MK_LT] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `e:real` THEN ASM_SMT_TAC[beal_asym_le; EVENTUALLY_MONO];
    EXISTS_TAC `e / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &4` o
      GEN_REWRITE_RULE I [beal_asym_le]) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

(* The standard part: a linear left inverse of the constants, chosen *)
let beal_asym_st = new_definition
 `beal_asym_st (u:(I)net) =
    @s:(I->real)->real.
      (!x y. s (\i. x i + y i) = s x + s y) /\
      (!c x. s (\i. c * x i) = c * s x) /\
      (!x. beal_asym_eq u x (\i. &0) ==> s x = &0) /\
      (!a. s (\i. a) = a)`;;

(* the existence of such a functional *)
let BEAL_ASYM_ST_EXISTS = prove
 (`!u:(I)net.
        lib_ultrafilter u
        ==> ?s:(I->real)->real.
              (!x y. s (\i. x i + y i) = s x + s y) /\
              (!c x. s (\i. c * x i) = c * s x) /\
              (!x. beal_asym_eq u x (\i. &0) ==> s x = &0) /\
              (!a. s (\i. a) = a)`,
  GEN_TAC THEN REWRITE_TAC[lib_ultrafilter] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{x:I->real | ?c. (x ---> c) u}`; `reallim (u:(I)net)`]
    BEAL_ASYM_SUPPORT_LINEAR_EXTENSION) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[REALLIM_ADD];
      MESON_TAC[REALLIM_LMUL];
      ASM_SMT_TAC[REALLIM_ADD; REALLIM_UNIQUE; reallim];
      ASM_SMT_TAC[REALLIM_LMUL; REALLIM_UNIQUE; reallim]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_ASYM_EQ_CONST; REALLIM_CONST; REALLIM_UNIQUE;
    reallim]);;

(* The standard part is linear, respects equality and fixes the constants *)
let BEAL_ASYM_ST = prove
 (`!u:(I)net.
        lib_ultrafilter u
        ==> (!x y. beal_asym_st u (\i. x i + y i) =
                   beal_asym_st u x + beal_asym_st u y) /\
            (!c x. beal_asym_st u (\i. c * x i) = c * beal_asym_st u x) /\
            (!x. beal_asym_eq u x (\i. &0) ==> beal_asym_st u x = &0) /\
            (!a. beal_asym_st u (\i. a) = a)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_ASYM_ST_EXISTS) THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM beal_asym_st]);;

(* congruence of beal_asym_st: from linearity *)
let BEAL_ASYM_ST_CONG = prove
 (`!(u:(I)net) x y.
        lib_ultrafilter u /\ beal_asym_eq u x y
        ==> beal_asym_st u x = beal_asym_st u y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_ASYM_ST) THEN
  SUBGOAL_THEN `beal_asym_eq (u:(I)net) (\i. x i - y i) (\i. &0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `beal_asym_eq (u:(I)net) x y` THEN
    REWRITE_TAC[beal_asym_eq; beal_asym_le;
                REAL_ARITH `x - y <= &0 + e <=> x <= y + e`;
                REAL_ARITH `&0 <= x - y + e <=> y <= x + e`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`\i:I. (x:I->real) i - y i`; `y:I->real`]) THEN
  ASM_SIMP_TAC[REAL_SUB_ADD; ETA_AX; REAL_ADD_LID]);;

let BEAL_ASYM_ARITH_TAC_PTH_1 = prove
 (`!(u:(I)net) x y e n.
      beal_asym_le u x y /\ &0 < e
      ==> eventually (\i. x i <= y i + e / &(SUC n)) u`,
  ASM_SMT_TAC[beal_asym_le; REAL_LT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Linear arithmetic of asymptotic quantities: the goal beal_asym_le u F G   *)
(* (or beal_asym_eq u F G) follows from the theorems ths, each of the form   *)
(* beal_asym_le u x y or beal_asym_eq u x y, when F i <= G i + e follows by  *)
(* real linear arithmetic from the inequalities x i <= y i + e / &n at the   *)
(* same index i (n the number of inequalities used).                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_ASYM_ARITH_TAC =
  fun ths ->
    let ths' = flat(map (CONJUNCTS o REWRITE_RULE[beal_asym_eq]) ths) in
    let n = mk_small_numeral(length ths' - 1) in
    let one_goal : tactic =
      REWRITE_TAC[beal_asym_le] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      (if ths' = [] then MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[]
       else
        MAP_EVERY (fun th ->
          MP_TAC(SPEC n (MATCH_MP BEAL_ASYM_ARITH_TAC_PTH_1 (CONJ th (ASSUME
            `&0 < e`))))) ths' THEN
        REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
        REWRITE_TAC[]) THEN
      CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN GEN_TAC THEN
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD in
    REWRITE_TAC[beal_asym_eq] THEN REPEAT CONJ_TAC THEN one_goal;;

let BEAL_ASYM_LINARITH_TAC_POS_DIV = prove
 (`!e. &0 < e ==> &0 < e / &1048576`, REAL_ARITH_TAC);;

let BEAL_ASYM_LINARITH_TAC_POS_ONE = REAL_ARITH `&0 < &1 / &1048576`;;

let BEAL_ASYM_LINARITH_TAC_LE_INST = prove
 (`!(u:(I)net) x y.
      beal_asym_le u x y
      ==> !e. &0 < e ==> eventually (\i. x i <= y i + e) u`,
  REWRITE_TAC[beal_asym_le]);;

let BEAL_ASYM_LINARITH_TAC_LT_LEMMA = prove
 (`!(u:(I)net) x y.
      lib_ultrafilter u /\ ~beal_asym_le u y x
      ==> ?d. &0 < d /\ beal_asym_le u (\i. x i + d) y`,
  MESON_TAC[BEAL_ASYM_LT_ADD]);;

let BEAL_ASYM_LINARITH_TAC_EV_AND = prove
 (`!(u:(I)net) p q.
      eventually p u /\ eventually q u ==> eventually (\i. p i /\ q i) u`,
  REWRITE_TAC[EVENTUALLY_AND]);;

let BEAL_ASYM_LINARITH_TAC_EV_ALL = prove
 (`!(u:(I)net) p. (!i. p i) ==> eventually p u`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY]);;

let BEAL_ASYM_LINARITH_TAC_EV_MONO = prove
 (`!(u:(I)net) p q.
      eventually p u ==> (!i. p i ==> q i) ==> eventually q u`,
  MESON_TAC[EVENTUALLY_MONO]);;

let BEAL_ASYM_LINARITH_TAC_NONTRIV = prove
 (`!u:(I)net. lib_ultrafilter u ==> eventually (\i. F) u ==> F`,
  REWRITE_TAC[lib_ultrafilter; trivial_limit] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* PART 2: the general arithmetic tactic, the laws of the ordered vector     *)
(* space that the encoding needs, and the remaining theorems.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* BEAL_ASYM_LINARITH_TAC ths: linear arithmetic of asymptotic quantities,   *)
(* strict inequalities included. The theorems ths (conjunctions are split)   *)
(* may be, for the net u of the goal:                                        *)
(*   beal_asym_le u x y, beal_asym_eq u x y        asymptotic relations      *)
(*   ~beal_asym_le u y x                           the strict order x < y    *)
(*   eventually P u, !i. P i                       facts at the indices      *)
(*   lib_ultrafilter u                             (also taken from the      *)
(*                                                 assumptions; needed for   *)
(*                                                 strict relations and for  *)
(*                                                 the goal F only)          *)
(*   anything else                                 real facts (0 <= t, ...)  *)
(* and the goal may be                                                       *)
(*   beal_asym_le u F G, beal_asym_eq u F G, a conjunction of such,          *)
(*   ~beal_asym_le u G F (that is F < G), eventually P u, or F (false).      *)
(* The goal must follow by REAL linear arithmetic at each index i from the   *)
(* relations x i <= y i + s with a small slack s > 0 (and x i + d <= y i + s *)
(* with a gap d > 0 for a strict relation). Coefficients may be any numerals *)
(* (the slack is e / 2^20); a product t * x i with a symbolic t is an atom,  *)
(* so scale the hypotheses first (BEAL_ASYM_LE_LMUL, _EQ_LMUL, _LT_LMUL).    *)
(* max, min and abs at the indices are understood. A strict goal, the goal F *)
(* and a goal eventually P u are proved with slacks proportional to 1, to    *)
(* the gaps of the strict hypotheses and to the terms c of the real facts    *)
(* &0 < c among ths. Only ths are used, not the assumptions (except          *)
(* lib_ultrafilter u); BEAL_ASYM_ASM_ARITH_TAC ths adds the assumptions that *)
(* are not universally quantified.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_ASYM_LINARITH_TAC : thm list -> tactic =
  let is_const_app name n tm =
    let h,args = strip_comb tm in
    is_const h && fst(dest_const h) = name && length args = n in
  let is_le = is_const_app "beal_asym_le" 3
  and is_eq = is_const_app "beal_asym_eq" 3
  and is_ev = is_const_app "eventually" 2
  and is_uf = is_const_app "lib_ultrafilter" 1 in
  let is_lt tm = is_neg tm && is_le (rand tm) in
  let net_of tm =
    if is_le tm || is_eq tm then el 0 (snd(strip_comb tm))
    else if is_lt tm then el 0 (snd(strip_comb(rand tm)))
    else if is_ev tm then rand tm
    else failwith "net_of" in
  let rec first_net tms =
    match tms with
      [] -> failwith "BEAL_ASYM_LINARITH_TAC: no asymptotic relation"
    | tm::rest -> (try net_of tm with Failure _ -> first_net rest) in
  let zero = `&0` and f_tm = `F` in
  let is_pos tm = is_binary "real_lt" tm && lhand tm = zero in
  let rec main ths (asl,w as gl) =
    if is_conj w then (CONJ_TAC THEN main ths) gl else
    let ths = flat (map CONJUNCTS ths) in
    let u = try net_of w with Failure _ -> first_net (map concl ths) in
    let ity = hd(snd(dest_type(type_of u))) in
    let about tm = (try net_of tm = u with Failure _ -> false) in
    let les = filter (fun th -> is_le (concl th) && about (concl th)) ths
    and eqs = filter (fun th -> is_eq (concl th) && about (concl th)) ths
    and lts = filter (fun th -> is_lt (concl th) && about (concl th)) ths
    and evs = filter (fun th -> is_ev (concl th) && about (concl th)) ths
    and alls = filter (fun th -> is_forall (concl th) &&
                                 type_of(fst(dest_forall(concl th))) = ity) ths
    and ufs = filter (fun th -> is_uf (concl th) && rand(concl th) = u) ths in
    let used = les @ eqs @ lts @ evs @ alls @ ufs in
    let sides =
      filter (fun th -> not (exists (fun th' -> th' == th) used) &&
                        not (is_forall (concl th))) ths in
    let les =
      les @ flat (map (CONJUNCTS o GEN_REWRITE_RULE I [beal_asym_eq]) eqs)
    and evs = evs @ map (fun th -> MATCH_MP (ISPEC u
      BEAL_ASYM_LINARITH_TAC_EV_ALL) th) alls in
    let avoid0 = itlist (union o thm_frees) ths
                  (itlist (union o frees o concl o snd) asl (frees w)) in
    let get_uf (asl,w) =
      match ufs with
        th::_ -> th
      | [] -> (try snd(find (fun (_,th) -> is_uf (concl th) &&
                                           rand(concl th) = u) asl)
               with Failure _ -> failwith
                 "BEAL_ASYM_LINARITH_TAC: lib_ultrafilter u is needed") in
    (* choose the gaps of the strict hypotheses *)
    let rec strict lts acc pos (k:thm list -> thm list -> tactic) : tactic =
      match lts with
        [] -> k acc pos
      | th::rest ->
          fun (asl,w as gl) ->
            let avoid = itlist (union o frees o concl o snd) asl
                          (union (frees w) avoid0) in
            let d = variant avoid `d:real` in
            let uf = get_uf gl in
            X_CHOOSE_THEN d (CONJUNCTS_THEN2 ASSUME_TAC
              (fun leth -> strict rest (leth::acc)
                             (ASSUME (mk_binary "real_lt" (zero,d))::pos) k))
             (MATCH_MP BEAL_ASYM_LINARITH_TAC_LT_LEMMA (CONJ uf th)) gl in
    let instantiate les slacks =
      flat (map (fun th -> map (fun sth ->
                   MP (SPEC (rand(concl sth)) (MATCH_MP
                     BEAL_ASYM_LINARITH_TAC_LE_INST th)) sth)
                 slacks) les) in
    let finish facts (poss:thm list) : tactic =
      (if facts = [] then MATCH_MP_TAC(ISPEC u BEAL_ASYM_LINARITH_TAC_EV_ALL)
       else MATCH_MP_TAC(MATCH_MP BEAL_ASYM_LINARITH_TAC_EV_MONO
              (end_itlist (fun a b -> MATCH_MP BEAL_ASYM_LINARITH_TAC_EV_AND
                           (CONJ a b)) facts))) THEN
      GEN_TAC THEN BETA_TAC THEN
      MAP_EVERY MP_TAC (sides @ poss) THEN
      (REAL_ARITH_TAC ORELSE CONV_TAC REAL_FIELD) in
    let gaps poss =
      BEAL_ASYM_LINARITH_TAC_POS_ONE ::
      map (MATCH_MP BEAL_ASYM_LINARITH_TAC_POS_DIV) (poss @ filter (is_pos o
        concl) sides) in
    let refute les0 : tactic =
      strict lts les0 []
       (fun les poss gl ->
          (MATCH_MP_TAC(MATCH_MP BEAL_ASYM_LINARITH_TAC_NONTRIV (get_uf gl)) THEN
           finish (instantiate les (gaps poss) @ evs) poss) gl) in
    if is_eq w then
      (GEN_REWRITE_TAC I [beal_asym_eq] THEN CONJ_TAC THEN main ths) gl
    else if is_le w then
      let e = variant avoid0 `e:real` in
      let ethm = ASSUME (mk_binary "real_lt" (zero,e)) in
      (GEN_REWRITE_TAC I [beal_asym_le] THEN X_GEN_TAC e THEN DISCH_TAC THEN
       strict lts les []
        (fun les poss ->
           finish (instantiate les [MATCH_MP BEAL_ASYM_LINARITH_TAC_POS_DIV ethm]
                   @ evs)
                  (ethm::poss))) gl
    else if is_lt w then
      DISCH_THEN(fun th -> refute (th::les)) gl
    else if w = f_tm then refute les gl
    else if is_ev w then
      strict lts les []
       (fun les poss -> finish (instantiate les (gaps poss) @ evs) poss) gl
    else failwith
      "BEAL_ASYM_LINARITH_TAC: the goal is not an asymptotic relation" in
  main;;

(* A test: a contradiction after scaling by the symbolic coefficients 1 - t  *)
(* and t                                                                     *)
let BEAL_ASYM_TEST_SCALED = prove
 (`!(u:(I)net) k fr gr fs gs t.
        lib_ultrafilter u /\
        beal_asym_le u k (\i. (&1 - t) * fr i + t * gr i) /\
        beal_asym_le u (\i. (&1 - t) * fr i) (\i. (&1 - t) * fs i) /\
        ~beal_asym_le u (\i. t * gs i) (\i. t * gr i) /\
        beal_asym_eq u k (\i. (&1 - t) * fs i + t * gs i)
        ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* beal_asym_eq is an equivalence relation compatible with the order, and    *)
(* the laws of the ordered vector space, with the congruences of the         *)
(* pointwise operations.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_ASYM_EQ_REFL = prove
 (`!(u:(I)net) x. beal_asym_eq u x x`,
  REWRITE_TAC[beal_asym_eq; BEAL_ASYM_LE_REFL]);;

let BEAL_ASYM_EQ_SYM = prove
 (`!(u:(I)net) x y. beal_asym_eq u x y <=> beal_asym_eq u y x`,
  REWRITE_TAC[beal_asym_eq] THEN MESON_TAC[]);;

let BEAL_ASYM_EQ_TRANS = prove
 (`!(u:(I)net) x y z.
        beal_asym_eq u x y /\ beal_asym_eq u y z ==> beal_asym_eq u x z`,
  REWRITE_TAC[beal_asym_eq] THEN MESON_TAC[BEAL_ASYM_LE_TRANS]);;

let BEAL_ASYM_LE_ANTISYM = prove
 (`!(u:(I)net) x y.
        beal_asym_le u x y /\ beal_asym_le u y x <=> beal_asym_eq u x y`,
  REWRITE_TAC[beal_asym_eq]);;

(* the order and the equality respect equality *)
let BEAL_ASYM_LE_CONG = prove
 (`!(u:(I)net) x x' y y'.
        beal_asym_eq u x x' /\ beal_asym_eq u y y'
        ==> (beal_asym_le u x y <=> beal_asym_le u x' y')`,
  REWRITE_TAC[beal_asym_eq] THEN MESON_TAC[BEAL_ASYM_LE_TRANS]);;

let BEAL_ASYM_EQ_CONG = prove
 (`!(u:(I)net) x x' y y'.
        beal_asym_eq u x x' /\ beal_asym_eq u y y'
        ==> (beal_asym_eq u x y <=> beal_asym_eq u x' y')`,
  REWRITE_TAC[beal_asym_eq] THEN MESON_TAC[BEAL_ASYM_LE_TRANS]);;

let BEAL_ASYM_LE_LADD = prove
 (`!(u:(I)net) x y z.
        beal_asym_le u x y
        ==> beal_asym_le u (\i. z i + x i) (\i. z i + y i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_LE_ADD2 = prove
 (`!(u:(I)net) x x' y y'.
        beal_asym_le u x x' /\ beal_asym_le u y y'
        ==> beal_asym_le u (\i. x i + y i) (\i. x' i + y' i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* A symbolic coefficient, which the tactic does not do by itself *)
let BEAL_ASYM_LE_LMUL = prove
 (`!(u:(I)net) c x y.
        &0 <= c /\ beal_asym_le u x y
        ==> beal_asym_le u (\i. c * x i) (\i. c * y i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_asym_le] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (c + &1)`) THEN ASM_SMT_TAC[EVENTUALLY_MONO;
    REAL_LE_LMUL; REAL_DIV_LMUL; REAL_LT_DIV]);;

let BEAL_ASYM_EQ_LMUL = prove
 (`!(u:(I)net) c x y.
        beal_asym_eq u x y ==> beal_asym_eq u (\i. c * x i) (\i. c * y i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_asym_eq] THEN STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= c \/ &0 <= --c`) THENL
   [ASM_SIMP_TAC[BEAL_ASYM_LE_LMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `--c:real`; `x:I->real`; `y:I->real`]
    BEAL_ASYM_LE_LMUL) THEN
  MP_TAC(ISPECL [`u:(I)net`; `--c:real`; `y:I->real`; `x:I->real`]
    BEAL_ASYM_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_le (u:(I)net) (\i. --c * y i) (\i. --c * x i)`;
    ASSUME `beal_asym_le (u:(I)net) (\i. --c * x i) (\i. --c * y i)`]);;

let BEAL_ASYM_LT_LMUL = prove
 (`!(u:(I)net) c x y.
        &0 < c /\ ~beal_asym_le u y x
        ==> ~beal_asym_le u (\i. c * y i) (\i. c * x i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `inv c:real`; `\i:I. c * (y:I->real) i`;
                 `\i:I. c * (x:I->real) i`] BEAL_ASYM_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_MUL_ASSOC;
               REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID; ETA_AX]);;

(* Monotonicity and congruence of finite sums *)
let BEAL_ASYM_LE_SUM = prove
 (`!(u:(I)net) (s:C->bool) x y.
        FINITE s /\ (!j. j IN s ==> beal_asym_le u (x j) (y j))
        ==> beal_asym_le u (\i. sum s (\j. x j i)) (\i. sum s (\j. y j i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; BEAL_ASYM_LE_REFL; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:C->I->real`; `y:C->I->real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_le (u:(I)net) ((x:C->I->real) a) (y a)`;
    ASSUME `beal_asym_le (u:(I)net) (\i. sum s (\j:C. x j i))
                                    (\i. sum s (\j. y j i))`]);;

let BEAL_ASYM_EQ_SUM = prove
 (`!(u:(I)net) (s:C->bool) x y.
        FINITE s /\ (!j. j IN s ==> beal_asym_eq u (x j) (y j))
        ==> beal_asym_eq u (\i. sum s (\j. x j i)) (\i. sum s (\j. y j i))`,
  ASM_SMT_TAC[beal_asym_eq; BEAL_ASYM_LE_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The remaining theorems: equality and order through the representatives,   *)
(* the constants, the standard part.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_ASYM_MK_EQ = prove
 (`!(u:(I)net) f g.
        beal_asym_eq u f g <=> ((\i. f i - g i) ---> &0) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM BEAL_ASYM_EQ_CONST] THEN EQ_TAC THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_MK_EQ_ZERO = prove
 (`!(u:(I)net) f. beal_asym_eq u f (\i. &0) <=> (f ---> &0) u`,
  REWRITE_TAC[BEAL_ASYM_EQ_CONST]);;

let BEAL_ASYM_MK_CONGR = prove
 (`!(u:(I)net) f g.
        eventually (\i. f i = g i) u ==> beal_asym_eq u f g`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_CONST_INJ = prove
 (`!(u:(I)net) a b.
        lib_ultrafilter u ==> (beal_asym_eq u (\i. a) (\i. b) <=> a = b)`,
  ASM_SMT_TAC[lib_ultrafilter; BEAL_ASYM_EQ_CONST; REALLIM_CONST_EQ]);;

let BEAL_ASYM_PRE_EQ = prove
 (`!(u:(I)net) f g. beal_asym_eq u f g ==> beal_asym_le u f g`,
  SIMP_TAC[beal_asym_eq]);;

let BEAL_ASYM_PRE_EV = prove
 (`!(u:(I)net) f g.
        eventually (\i. f i <= g i) u ==> beal_asym_le u f g`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_MONOTONE_MK = prove
 (`!(u:(I)net) f g. (!i. f i <= g i) ==> beal_asym_le u f g`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_CONST_LE = prove
 (`!(u:(I)net) a b.
        lib_ultrafilter u ==> (beal_asym_le u (\i. a) (\i. b) <=> a <= b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
    ONCE_REWRITE_TAC[GSYM REAL_SUB_LT] THEN DISCH_TAC THEN
    BEAL_ASYM_LINARITH_TAC
     [ASSUME `beal_asym_le (u:(I)net) (\i. a) (\i. b)`;
      ASSUME `&0 < a - b`];
    DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th])]);;

let BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST = prove
 (`!(u:(I)net) x y.
        (!e. &0 < e ==> beal_asym_le u x (\i. y i + e))
        ==> beal_asym_le u x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_asym_le] THEN ASM_SMT_TAC[REAL_HALF;
    EVENTUALLY_MONO]);;

let BEAL_ASYM_EQ_OF_FORALL_ABS_SUB_LE_CONST = prove
 (`!(u:(I)net) x y.
        (!e. &0 < e ==> beal_asym_le u (\i. abs (x i - y i)) (\i. e))
        ==> beal_asym_eq u x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_asym_eq] THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_EXISTS_EQ_CONST = prove
 (`!(u:(I)net) x a b.
        lib_ultrafilter u /\
        beal_asym_le u (\i. a) x /\ beal_asym_le u x (\i. b)
        ==> ?c. beal_asym_eq u x (\i. c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_ASYM_EQ_CONST] THEN
  MP_TAC(ISPECL [`u:(I)net`; `x:I->real`; `a - &1`; `b + &1`]
    BEAL_NETS_ULTRAFILTER_REAL_LIMIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]] THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_le (u:(I)net) (\i. a) x`;
    ASSUME `beal_asym_le (u:(I)net) x (\i. b)`]);;

let BEAL_ASYM_ST_CONST = prove
 (`!(u:(I)net) a. lib_ultrafilter u ==> beal_asym_st u (\i. a) = a`,
  SIMP_TAC[BEAL_ASYM_ST]);;

let BEAL_ASYM_CONST_ST = prove
 (`!(u:(I)net) x a b.
        lib_ultrafilter u /\
        beal_asym_le u (\i. a) x /\ beal_asym_le u x (\i. b)
        ==> beal_asym_eq u (\i. beal_asym_st u x) x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c:real` o MATCH_MP BEAL_ASYM_EXISTS_EQ_CONST) THEN
  SUBGOAL_THEN `beal_asym_st (u:(I)net) x = c` SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_ASYM_ST_CONG; BEAL_ASYM_ST_CONST];
    ONCE_REWRITE_TAC[BEAL_ASYM_EQ_SYM] THEN ASM_REWRITE_TAC[]]);;

let BEAL_ASYM_CONST_ST_OF_NONNEG = prove
 (`!(u:(I)net) x b.
        lib_ultrafilter u /\
        beal_asym_le u (\i. &0) x /\ beal_asym_le u x (\i. b)
        ==> beal_asym_eq u (\i. beal_asym_st u x) x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_ASYM_CONST_ST]);;

(* ------------------------------------------------------------------------- *)
(* From here on BEAL_ASYM_ARITH_TAC is the general tactic: linear relations  *)
(* with strict relations, large coefficients, eventual hypotheses and        *)
(* conclusions.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_ASYM_ARITH_TAC = BEAL_ASYM_LINARITH_TAC;;

let BEAL_ASYM_ASM_ARITH_TAC ths : tactic =
  ASSUM_LIST(fun asl ->
    BEAL_ASYM_LINARITH_TAC(ths @ filter (not o is_forall o concl) asl));;

(* ------------------------------------------------------------------------- *)
(* The same for relations whose terms carry bound variables. The arithmetic  *)
(* compares atoms syntactically, so alpha-equivalent atoms that come from    *)
(* different theorems are different atoms to it. BEAL_ASYM_CANON_CONV        *)
(* renames every bound variable to a name fixed by the nesting height of its *)
(* abstraction; BEAL_ASYM_CANON_ARITH_TAC rw ths is the arithmetic from the  *)
(* asymptotic relations among the assumptions and the facts ths, after all   *)
(* of them and the goal are rewritten with rw and made canonical.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_ASYM_CANON_CONV : conv =
  let rec canon tm =
    match tm with
      Abs(v,b) ->
        let thb,h = canon b in
        let th1 = ABS v thb in
        let tm1 = rand(concl th1) in
        let v' = variant (frees tm1)
                   (mk_var("bv" ^ string_of_int h,type_of v)) in
        TRANS th1 (ALPHA_CONV v' tm1),h + 1
    | Comb(f,x) ->
        let thf,hf = canon f and thx,hx = canon x in
        MK_COMB(thf,thx),max hf hx
    | _ -> REFL tm,0 in
  fun tm -> fst(canon tm);;

let BEAL_ASYM_CANON_ARITH_TAC (rw:thm list) (ths:thm list) : tactic =
  let conv = REWRITE_CONV rw THENC BEAL_ASYM_CANON_CONV in
  let is_asym tm =
    try let c = fst(dest_const(fst(strip_comb tm))) in
        c = "beal_asym_eq" || c = "beal_asym_le"
    with Failure _ -> false in
  fun (asl,w as gl) ->
    let asms = filter (is_asym o concl) (map snd asl) in
    (CONV_TAC conv THEN
     BEAL_ASYM_LINARITH_TAC (map (CONV_RULE conv) (ths @ asms))) gl;;

type_invention_error := false;;
