(* ========================================================================= *)
(* A tactic for transferring price inequalities: an affine inequality or     *)
(* equality in the prices of an oracle b that is simulated by a family of    *)
(* oracles (beal_wp_test_price_transfer k b s) is reduced to the same        *)
(* statement for every oracle of the family.                                 *)
(*                                                                           *)
(*   BEAL_WP_TEST_PRICE_TRANSFERLE, BEAL_WP_TEST_PRICE_TRANSFEREQ            *)
(*       the forms of BEAL_WP_TEST_PRICE_TRANSFER_LE, _TRANSFER_EQ           *)
(*       (Beal/beal_window_price_test_price.ml) that the tactic applies      *)
(*   BEAL_WP_PF_AFFINE_TAC : thm list -> tactic                              *)
(*   BEAL_WP_TRANSFER_PRICE_TAC : thm list -> thm -> tactic                  *)
(*                                                                           *)
(* The tactics.                                                              *)
(* - BEAL_WP_PF_AFFINE_TAC ths proves a goal beal_wp_test_price_aff k f.     *)
(*   With f = \b. e it recognizes: e without b (a constant); a cost b A t;   *)
(*   e1 + e2; e1 - e2; --e1; c * e1 and e1 * c with c free of b; e1 / c;     *)
(*   sum s (\i. e1). Any other expression (a defined quantity such as a      *)
(*   normalized cost) is unfolded once with the equations ths                *)
(*   (PURE_ONCE_REWRITE_CONV, then beta reduction) and tried again; a        *)
(*   function f that is not an abstraction is first eta-expanded. Depth      *)
(*   limit 256. The typing remains as SUBGOALS when it is not among the      *)
(*   assumptions: for every cost b A t the three goals                       *)
(*   FINITE (beal_cone_env_carrier A), ~(beal_cone_env_carrier A = {}),      *)
(*   beal_wp_test k A t (in this order); for every sum the goal FINITE s     *)
(*   (solved for numeral segments and explicit finite sets).                 *)
(* - BEAL_WP_TRANSFER_PRICE_TAC ths th, for                                  *)
(*   th : |- beal_wp_test_price_transfer k b s (or a theorem that the        *)
(*   equations ths rewrite to this form, such as a hypothesis                *)
(*   beal_wp_test_price_at of Beal/beal_window_price_system.ml), applies to  *)
(*   a goal l <= r, l = r or l >= r between reals. The term b (a variable    *)
(*   or not) is abstracted in the goal, the two sides are shown affine by    *)
(*   BEAL_WP_PF_AFFINE_TAC ths, and the FIRST subgoal is                     *)
(*       !c. c IN s ==> l[c] <= r[c]            (or = )                      *)
(*   beta-reduced; for s = {f z | P z} or IMAGE f u it is put in the form    *)
(*   !z. P z ==> l[f z] <= r[f z]. The side goals of the two affine goals    *)
(*   follow it.                                                              *)
(* Inputs: Beal/beal_window_price_test_price.ml.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_test_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* BEAL_WP_TEST_PRICE_TRANSFER_LE with the hypothesis on the family as a     *)
(* separate antecedent                                                       *)
let BEAL_WP_TEST_PRICE_TRANSFERLE = prove
 (`!(k:K ring) b s f g.
        beal_wp_test_price_transfer k b s /\
        beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g
        ==> (!c. c IN s ==> f c <= g c) ==> f b <= g b`,
  REWRITE_TAC[beal_wp_test_price_transfer] THEN MESON_TAC[]);;

let BEAL_WP_TEST_PRICE_TRANSFEREQ = prove
 (`!(k:K ring) b s f g.
        beal_wp_test_price_transfer k b s /\
        beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g
        ==> (!c. c IN s ==> f c = g c) ==> f b = g b`,
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_TRANSFER_EQ]);;

(* ------------------------------------------------------------------------- *)
(* BEAL_WP_PF_AFFINE_TAC: recognizes affine expressions in prices, with      *)
(* constants, sums, differences, products or quotients by constants, and     *)
(* finite sums; unfolds the definitions ths when necessary.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_PF_AFFINE_TAC =
  let side_tac = REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC)
  and fin_tac =
    TRY(FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
        (REWRITE_TAC[FINITE_NUMSEG; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE;
                     FINITE_INSERT; FINITE_EMPTY] THEN NO_TAC)) in
  let rec tac ths n (asl,w as gl) =
    if n = 0 then failwith "BEAL_WP_PF_AFFINE_TAC: expression too deep" else
    let next = tac ths (n - 1) in
    let fn = rand w in
    if not (is_abs fn) then
      let bv = genvar(fst(dest_fun_ty(type_of fn))) in
      let eth = SYM(ETA_CONV(mk_abs(bv,mk_comb(fn,bv)))) in
      (CONV_TAC(RAND_CONV(K eth)) THEN next) gl
    else
    let b,e = dest_abs fn in
    let unfold gl =
      (CONV_TAC(RAND_CONV(ABS_CONV(CHANGED_CONV
         (PURE_ONCE_REWRITE_CONV ths THENC TOP_DEPTH_CONV BETA_CONV)))) THEN
       next) gl in
    if not (vfree_in b e) then
      MATCH_ACCEPT_TAC BEAL_WP_TEST_PRICE_AFF_CONST gl else
    match e with
      Comb(Comb(v,_),_) when v = b ->
        (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_COST THEN side_tac) gl
    | Comb(Comb(Const("real_add",_),_),_) ->
        (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_ADD THEN CONJ_TAC THEN next) gl
    | Comb(Comb(Const("real_sub",_),_),_) ->
        (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_SUB THEN CONJ_TAC THEN next) gl
    | Comb(Const("real_neg",_),_) ->
        (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_NEG THEN next) gl
    | Comb(Comb(Const("real_mul",_),l),r) ->
        if not (vfree_in b l) then
          (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_CONST_MUL THEN next) gl
        else if not (vfree_in b r) then
          (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_MUL_CONST THEN next) gl
        else (try unfold gl with Failure _ ->
              failwith "BEAL_WP_PF_AFFINE_TAC: product of two prices")
    | Comb(Comb(Const("real_div",_),l),r) when not (vfree_in b r) ->
        (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_DIV_CONST THEN next) gl
    | Comb(Comb(Const("sum",_),_),Abs(_,_)) ->
        (MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_SUM THEN CONJ_TAC THENL
          [fin_tac; GEN_TAC THEN DISCH_TAC THEN next]) gl
    | _ ->
        (try unfold gl with Failure _ ->
         failwith ("BEAL_WP_PF_AFFINE_TAC: unrecognized expression " ^
                   string_of_term e)) in
  fun ths -> tac ths 256;;

(* ------------------------------------------------------------------------- *)
(* BEAL_WP_TRANSFER_PRICE_TAC ths th: for th a transfer to the oracle b,     *)
(* reduce an affine inequality (or equality) in prices for the oracle b to   *)
(* showing it with each oracle of the family.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TRANSFER_PRICE_TAC =
  let is_transfer tm =
    match tm with
      Comb(Comb(Comb(Const("beal_wp_test_price_transfer",_),_),_),_) -> true
    | _ -> false in
  let rec expose ths n th =
    if is_transfer(concl th) then th
    else if n = 0 then failwith "expose"
    else expose ths (n - 1)
          (CONV_RULE(CHANGED_CONV(PURE_ONCE_REWRITE_CONV ths)) th) in
  let ge_conv = GEN_REWRITE_CONV I [real_ge] in
  fun ths th ->
    let th' = try expose ths 16 th with Failure _ ->
              failwith "BEAL_WP_TRANSFER_PRICE_TAC: expected Transfer" in
    let k,b,s =
      match concl th' with
        Comb(Comb(Comb(_,k),b),s) -> k,b,s
      | _ -> failwith "BEAL_WP_TRANSFER_PRICE_TAC: expected Transfer" in
    let main (asl,w as gl) =
      let lem,l,r =
        match w with
          Comb(Comb(Const("real_le",_),l),r) ->
            BEAL_WP_TEST_PRICE_TRANSFERLE,l,r
        | Comb(Comb(Const("=",_),l),r) when type_of l = `:real` ->
            BEAL_WP_TEST_PRICE_TRANSFEREQ,l,r
        | _ -> failwith
                "BEAL_WP_TRANSFER_PRICE_TAC: expected equality or inequality" in
      let bv = genvar(type_of b) in
      let f = mk_abs(bv,subst [bv,b] l) and g = mk_abs(bv,subst [bv,b] r) in
      let th1 = ISPECL [k;b;s;f;g] lem in
      let th2 = CONV_RULE
       (RAND_CONV(BINOP2_CONV
          (BINDER_CONV(RAND_CONV(BINOP_CONV BETA_CONV)))
          (BINOP_CONV BETA_CONV))) th1 in
      let hyp2 = lhand(rand(concl th2)) in
      let eth =
       (TRY_CONV(GEN_REWRITE_CONV I [FORALL_IN_GSPEC; FORALL_IN_IMAGE]) THENC
        TOP_DEPTH_CONV BETA_CONV) hyp2 in
      SUBGOAL_THEN (rand(concl eth)) (fun h' ->
         let h = EQ_MP (SYM eth) h' in
         MP_TAC th2 THEN ANTS_TAC THENL
          [CONJ_TAC THENL
            [ACCEPT_TAC th';
             CONJ_TAC THEN BEAL_WP_PF_AFFINE_TAC ths];
           DISCH_THEN(fun i -> ACCEPT_TAC(MP i h))]) gl in
    CONV_TAC(TRY_CONV ge_conv) THEN main;;

type_invention_error := false;;
