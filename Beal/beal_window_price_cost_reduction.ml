(* ========================================================================= *)
(* The tactic BEAL_WP_REDUCE_TEST_COST_TAC, which converts a goal about      *)
(* prices in a zoom lab to one about reading costs, and its certificates.    *)
(* The file has no definition.                                               *)
(*                                                                           *)
(*   BEAL_WP_UNBILL_LE, _EQ            from the certificates of both sides:  *)
(*                                     the relation between the asymptotic   *)
(*                                     quantities gives that of the reals    *)
(*   BEAL_WP_UNBILL_REFL, _ADD, _SUB, _NEG, _LEFT, _RIGHT, _DIV, _SUM        *)
(*                                     the certificates of constants, sums,  *)
(*                                     differences, negatives, multiples,    *)
(*                                     quotients and finite sums             *)
(*   BEAL_WP_REDUCE_TEST_COST_TAC : term -> tactic                           *)
(*                                     the tactic                            *)
(*   BEAL_WP_UNBILL_INTERP             a use of the tactic, so that every    *)
(*                                     load tests it                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The ultrafilter is u:(I)net, with lib_ultrafilter u where the proof     *)
(*   uses that the constants embed (BEAL_WP_UNBILL_LE, _EQ); the constant    *)
(*   sequence of x is \i. x; the asymptotic quantities are sequences         *)
(*   a b:I->real; the certificate equations are beal_asym_eq u, the order is *)
(*   beal_asym_le u; a + b, a - b, -a, c * a are pointwise; the zero is      *)
(*   \i. &0.                                                                 *)
(* - Finite sums are sum s x with FINITE s (index type J).                   *)
(*   BEAL_WP_UNBILL_SUM asks for the certificates of the summands on s only. *)
(* - The tactic does not traverse finite sums (see its comment).             *)
(* Inputs: Beal/beal_window_price_standard.ml (BEAL_SM_CONST_TEST_PRICE, the *)
(* certificate of a price); Beal/beal_asymptotic.ml through it.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_standard.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The certificates: a certificate for a subexpression is an equality        *)
(* between the constant sequence of a real and an asymptotic quantity.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_UNBILL_LE = prove
 (`!(u:(I)net) x y a b.
        lib_ultrafilter u /\
        beal_asym_eq u (\i. x) a /\ beal_asym_eq u (\i. y) b
        ==> beal_asym_le u a b ==> x <= y`,
  ASM_SMT_TAC[BEAL_ASYM_CONST_LE; BEAL_ASYM_LE_CONG]);;

let BEAL_WP_UNBILL_EQ = prove
 (`!(u:(I)net) x y a b.
        lib_ultrafilter u /\
        beal_asym_eq u (\i. x) a /\ beal_asym_eq u (\i. y) b
        ==> beal_asym_eq u a b ==> x = y`,
  ASM_SMT_TAC[BEAL_ASYM_CONST_INJ; BEAL_ASYM_EQ_CONG]);;

let BEAL_WP_UNBILL_REFL = prove
 (`!(u:(I)net) x. beal_asym_eq u (\i. x) (\i. x)`,
  REWRITE_TAC[BEAL_ASYM_EQ_REFL]);;

let BEAL_WP_UNBILL_ADD = prove
 (`!(u:(I)net) x y a b.
        beal_asym_eq u (\i. x) a /\ beal_asym_eq u (\i. y) b
        ==> beal_asym_eq u (\i. x + y) (\i. a i + b i)`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_WP_UNBILL_SUB = prove
 (`!(u:(I)net) x y a b.
        beal_asym_eq u (\i. x) a /\ beal_asym_eq u (\i. y) b
        ==> beal_asym_eq u (\i. x - y) (\i. a i - b i)`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_WP_UNBILL_NEG = prove
 (`!(u:(I)net) x a.
        beal_asym_eq u (\i. x) a ==> beal_asym_eq u (\i. --x) (\i. --(a i))`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_WP_UNBILL_LEFT = prove
 (`!(u:(I)net) c x a.
        beal_asym_eq u (\i. x) a ==> beal_asym_eq u (\i. c * x) (\i. c * a i)`,
  ASM_SMT_TAC[BEAL_ASYM_EQ_LMUL]);;

let BEAL_WP_UNBILL_RIGHT = prove
 (`!(u:(I)net) c x a.
        beal_asym_eq u (\i. x) a ==> beal_asym_eq u (\i. x * c) (\i. c * a i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\i:I. x * c) = (\i. c * x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_WP_UNBILL_LEFT THEN ASM_REWRITE_TAC[]);;

let BEAL_WP_UNBILL_DIV = prove
 (`!(u:(I)net) c x a.
        beal_asym_eq u (\i. x) a
        ==> beal_asym_eq u (\i. x / c) (\i. inv c * a i)`,
  ASM_SIMP_TAC[real_div; BEAL_WP_UNBILL_RIGHT]);;

(* Finite sums (the certificates are needed on s only) *)
let BEAL_WP_UNBILL_SUM = prove
 (`!(u:(I)net) (s:J->bool) x a.
        FINITE s /\ (!j. j IN s ==> beal_asym_eq u (\i. x j) (a j))
        ==> beal_asym_eq u (\i. sum s x) (\i. sum s (\j. a j i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `s:J->bool`; `(\j i. x j):J->I->real`;
                 `a:J->I->real`] BEAL_ASYM_EQ_SUM) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The tactic.                                                               *)
(*                                                                           *)
(* BEAL_WP_REDUCE_TEST_COST_TAC zt, for a term zt (the scaled model Z),      *)
(* applies to a goal x <= y, x = y or x >= y between reals. Every            *)
(* subexpression beal_sm_test_price k v kappa zt A t that is reached through *)
(* +, -, negation, multiplication (one factor without price), division by a  *)
(* term without price is replaced by the value of the sequence               *)
(* beal_pc_read_cost (beal_sm_series zt) (\z. A) (beal_wp_test_read k v      *)
(* kappa zt A t), and the FIRST subgoal is                                   *)
(*     beal_asym_le (beal_sm_uu zt) (\i. x') (\i. y')      (or beal_asym_eq) *)
(* beta-reduced, where a side without price is the constant sequence. What   *)
(* the certificate BEAL_SM_CONST_TEST_PRICE needs remains as SUBGOALS after  *)
(* it when it is not among the assumptions: beal_sm_scaled_model k v kappa   *)
(* zt, beal_sm_window_laws k v kappa zt, and for every price the three goals *)
(* FINITE (beal_cone_env_carrier A), ~(beal_cone_env_carrier A = {}),        *)
(* beal_wp_test k A t. Finite sums are NOT traversed (the side conditions of *)
(* the summands depend on the index): use BEAL_WP_UNBILL_SUM by hand, with   *)
(* BEAL_SM_CONST_TEST_PRICE for the summands. It fails if no price of zt is  *)
(* found.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_REDUCE_TEST_COST_TAC =
  let is_price zt tm =
    match strip_comb tm with
      (c,[_;_;_;z;_;_]) ->
        is_const c && fst(dest_const c) = "beal_sm_test_price" && aconv z zt
    | _ -> false in
  let split_hyps th =
    if is_imp(concl th) then
      MP th (end_itlist CONJ (map ASSUME (conjuncts(lhand(concl th)))))
    else th in
  let leaf tm = split_hyps(ISPECL (snd(strip_comb tm)) BEAL_SM_CONST_TEST_PRICE) in
  let rec cert u zt e =
    if is_price zt e then Some(leaf e) else
    match e with
      Comb(Comb(Const("real_add",_),x),y) -> bin u zt BEAL_WP_UNBILL_ADD x y
    | Comb(Comb(Const("real_sub",_),x),y) -> bin u zt BEAL_WP_UNBILL_SUB x y
    | Comb(Const("real_neg",_),x) ->
        (match cert u zt x with
           Some th -> Some(MATCH_MP BEAL_WP_UNBILL_NEG th)
         | None -> None)
    | Comb(Comb(Const("real_mul",_),x),y) ->
        (match cert u zt y with
           Some th -> Some(MATCH_MP (ISPECL [u; x] BEAL_WP_UNBILL_LEFT) th)
         | None ->
            (match cert u zt x with
               Some th ->
                 Some(MATCH_MP (ISPECL [u; y] BEAL_WP_UNBILL_RIGHT) th)
             | None -> None))
    | Comb(Comb(Const("real_div",_),x),y) ->
        (match cert u zt x with
           Some th -> Some(MATCH_MP (ISPECL [u; y] BEAL_WP_UNBILL_DIV) th)
         | None -> None)
    | _ -> None
  and fill u e c =
    match c with
      Some th -> th
    | None -> ISPECL [u; e] BEAL_WP_UNBILL_REFL
  and bin u zt lemma x y =
    let a = cert u zt x and b = cert u zt y in
    if a = None && b = None then None
    else Some(MATCH_MP lemma (CONJ (fill u x a) (fill u y b))) in
  fun zt ->
    let u = mk_icomb(`beal_sm_uu:beal_sm->(beal_sm_iota)net`,zt) in
    let main lemma (asl,w) =
      let x = lhand w and y = rand w in
      let a = cert u zt x and b = cert u zt y in
      if a = None && b = None then
        failwith "BEAL_WP_REDUCE_TEST_COST_TAC: no price of this model"
      else
      let cx = fill u x a and cy = fill u y b in
      let sm = find
        (fun h -> match strip_comb h with
                    (c,_) -> is_const c &&
                             fst(dest_const c) = "beal_sm_scaled_model")
        (hyp cx @ hyp cy) in
      let thu = MATCH_MP BEAL_SM_UU (ASSUME sm) in
      let th = MATCH_MP lemma (CONJ thu (CONJ cx cy)) in
      let mn = lhand(concl th) in
      let thm = UNDISCH th in
      let missing = filter
        (fun h -> not(exists (fun (_,ath) -> aconv (concl ath) h) asl))
        (subtract (hyp thm) [mn]) in
      let cj = list_mk_conj(mn::missing) in
      let th1 = itlist DISCH (mn::missing) thm in
      let th2 = DISCH cj (rev_itlist (fun c th -> MP th c)
                                     (CONJUNCTS(ASSUME cj)) th1) in
      (MATCH_MP_TAC th2 THEN
       (if missing = [] then BETA_TAC
        else CONJ_TAC THENL [BETA_TAC; REPEAT CONJ_TAC])) (asl,w) in
    fun (asl,w) ->
      if is_eq w then main BEAL_WP_UNBILL_EQ (asl,w)
      else if is_binary "real_le" w then main BEAL_WP_UNBILL_LE (asl,w)
      else if is_binary "real_ge" w then
        (GEN_REWRITE_TAC I [real_ge] THEN main BEAL_WP_UNBILL_LE) (asl,w)
      else failwith
        "BEAL_WP_REDUCE_TEST_COST_TAC: expected equality or inequality";;

(* A test of the tactic at every load: the interpolation inequality for one  *)
(* scaled model (the step of BEAL_WP_TEST_PRICE_AT_COST_INTERP of            *)
(* Beal/beal_window_price_price.ml after the transfer)                       *)
let BEAL_WP_UNBILL_INTERP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t0 t1 t s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t0 /\ beal_wp_test k A t1 /\ beal_wp_test k A t /\
        &0 <= s /\ s <= &1 /\
        beal_pc_read_interp (beal_sm_series Z) (\z. A) s
          (beal_wp_test_read k v kappa Z A t0)
          (beal_wp_test_read k v kappa Z A t1)
          (beal_wp_test_read k v kappa Z A t)
        ==> beal_sm_test_price k v kappa Z A t <=
            (&1 - s) * beal_sm_test_price k v kappa Z A t0 +
            s * beal_sm_test_price k v kappa Z A t1`,
  REPEAT STRIP_TAC THEN BEAL_WP_REDUCE_TEST_COST_TAC `Z:beal_sm` THEN
  ASM_SMT_TAC[BEAL_PC_READ_INTERP_COST; BEAL_WP_TEST_READ; BEAL_SM_SERIES_U;
    BEAL_SM_SERIES]);;

type_invention_error := false;;
