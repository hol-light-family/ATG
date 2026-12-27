(* ========================================================================= *)
(* The content argument of the Segre bonus. If a subring D of a commutative  *)
(* ring contains the 2 n input coordinates x and all coefficients of their   *)
(* convolution paid at a bonus factor r, it contains every monomial in the   *)
(* inputs with many copies of that bonus (BEAL_SEGRE_SYNTHESIZE). The proof  *)
(* is a Gauss-lemma argument for the contents (the Z-spans of the            *)
(* coefficient families) in the idempotent semiring of the Z-submodules of   *)
(* the ring.                                                                 *)
(*                                                                           *)
(*   beal_segre_cont R J x          the content of the family x on the       *)
(*                                  index set J                              *)
(*   beal_segre_conv0 R m n x y k   the coefficient at k of the convolution  *)
(*                                  of x (length m) and y (length n)         *)
(* Theorems: BEAL_SEGRE_ELT, _CONT_LE, _CONT_ZERO, _CONT_SUCC, _CONV0_COMM,  *)
(* _FIRST_TERM, _TAIL, _EXPAND, _STEP, _EXTRACT, _EXTRACT_ALL, _MONOMIAL,    *)
(* _SYNTHESIZE.                                                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The commutative ring is R:A ring (Library/ringtheory.ml), first         *)
(*   argument of every constant.                                             *)
(* - The semiring of the Z-submodules of R is the vocabulary of the support  *)
(*   file Beal/beal_segre_support_submodule.ml: a submodule is an additive   *)
(*   subgroup M:A->bool (M subgroup_of ring_additive_group R), the order is  *)
(*   SUBSET, 0 is {ring_0 R}, 1 is beal_segre_zspan R {ring_1 R}, the span   *)
(*   of a set is beal_segre_zspan R s (Z a is the span of {a}), M + N is     *)
(*   ring_setadd R M N, M * N is beal_segre_zmul R M N, M ^ n is             *)
(*   beal_segre_zpow R M n.                                                  *)
(* - beal_segre_cont takes the index set J:B->bool of any type: {i | i < m}  *)
(*   for a family of length m (x:num->A, used at i < m only), (:num) for     *)
(*   the families beal_segre_conv0 R m n x y and beal_segre_coeff R n x.     *)
(*   The tail of a family x is \i. x (i + 1).                                *)
(* - beal_segre_conv0 takes the two lengths m n after the ring. The equation *)
(*   beal_segre_coeff R n x k =                                              *)
(*   beal_segre_conv0 R n n (\i. x (F,i)) (\j. x (T,j)) k,                   *)
(*   used in the proof of BEAL_SEGRE_SYNTHESIZE, is BEAL_SEGRE_COEFF_CONV0.  *)
(* - The inputs are x:bool#num->A and the exponents are k:bool#num->num, as  *)
(*   in Beal/beal_segre_coefficients.ml; the product over the inputs is      *)
(*   ring_product R {z | SND z < n}; the sums of natural numbers over the    *)
(*   numbers below n are nsum {i | i < n}; the minimum and the truncated     *)
(*   subtraction are MIN and - on num.                                       *)
(* - A subring is D:A->bool with D subring_of R.                             *)
(* - BEAL_SEGRE_EXPAND, _STEP, _EXTRACT_ALL are inclusions that hold in an   *)
(*   arbitrary idempotent commutative semiring; they are stated for the      *)
(*   additive subgroups of R with the operations above (the hypotheses       *)
(*   M subgroup_of ring_additive_group R are the typing; A in                *)
(*   BEAL_SEGRE_EXPAND and A, B in BEAL_SEGRE_STEP are subgroups because     *)
(*   they are sums) and are applied in BEAL_SEGRE_EXTRACT and                *)
(*   BEAL_SEGRE_SYNTHESIZE.                                                  *)
(* - BEAL_SEGRE_ELT has the typing hypothesis x i IN ring_carrier R;         *)
(*   BEAL_SEGRE_CONT_SUCC, _CONV0_COMM, _FIRST_TERM, _TAIL, _EXTRACT,        *)
(*   _MONOMIAL have the typing of the families on their index sets.          *)
(* - BEAL_SEGRE_SYNTHESIZE: r IN ring_carrier R; the typing of x follows     *)
(*   from x (b,i) IN D.                                                      *)
(* Lemmas: BEAL_SEGRE_CONV0 (typing of beal_segre_conv0, for every x y),     *)
(* BEAL_SEGRE_COEFF_CONV0.                                                   *)
(* Tools (prefix BEAL_SEGRE_CONTENT_): BEAL_SEGRE_CONTENT_SG_CARRIER,        *)
(* _SG_ZERO, _ZMUL_SYM, _ZMUL_LCOMM, _CONT_SUBGROUP and the tactic           *)
(* beal_segre_content_ac_tac, which proves an equation between two products  *)
(* (beal_segre_zmul) of the same factors by sorting them; the subgroup side  *)
(* conditions of the laws are found by beal_segre_content_sg from the form   *)
(* of the factor or among the assumptions. The semiring arguments of         *)
(* BEAL_SEGRE_STEP and BEAL_SEGRE_EXTRACT_ALL are chains of inclusions with  *)
(* these rearrangements.                                                     *)
(* Inputs: Beal/beal_segre_coefficients.ml (beal_segre_coeff,                *)
(* BEAL_SEGRE_COEFF_OF_GE); Beal/beal_segre_support_submodule.ml (the        *)
(* semiring of the Z-submodules).                                            *)
(* Used in Beal/beal_segre_bonus.ml (BEAL_SEGRE_CLOSED_DISCOUNT applies      *)
(* BEAL_SEGRE_SYNTHESIZE in the ring                                         *)
(* product_ring X (\x. beal_cone_pm_ring L) of the functions on X, to the    *)
(* subring {RESTRICTION X f | f IN M} of a closed leg,                       *)
(* Beal/beal_degree_power_a.ml).                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_coefficients.ml";;
needs "Beal/beal_segre_support_submodule.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Contents.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The content: the Z-span of the range of a family *)
let beal_segre_cont = new_definition
 `beal_segre_cont (R:A ring) (J:B->bool) (x:B->A) =
    beal_segre_zspan R (IMAGE x J)`;;

let BEAL_SEGRE_ELT = prove
 (`!(R:A ring) (J:B->bool) x i.
        i IN J /\ x i IN ring_carrier R ==> x i IN beal_segre_cont R J x`,
  ASM_SMT_TAC[beal_segre_cont; BEAL_SEGRE_ZSPAN_INC; FUN_IN_IMAGE]);;

let BEAL_SEGRE_CONT_LE = prove
 (`!(R:A ring) (J:B->bool) x C.
        C subgroup_of ring_additive_group R /\ (!i. i IN J ==> x i IN C)
        ==> beal_segre_cont R J x SUBSET C`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_cont] THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ZSPAN_MIN; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_SEGRE_CONT_ZERO = prove
 (`!(R:A ring) (x:num->A). beal_segre_cont R {i | i < 0} x = {ring_0 R}`,
  REWRITE_TAC[beal_segre_cont; CONJUNCT1 LT; EMPTY_GSPEC; IMAGE_CLAUSES;
              BEAL_SEGRE_ZSPAN_EMPTY]);;

let BEAL_SEGRE_CONT_SUCC = prove
 (`!(R:A ring) m (x:num->A).
        (!i. i < m + 1 ==> x i IN ring_carrier R)
        ==> beal_segre_cont R {i | i < m + 1} x =
            ring_setadd R (beal_segre_cont R {i | i < m} (\i. x (i + 1)))
                          (beal_segre_zspan R {x 0})`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_CONT_LE THEN
    ASM_SIMP_TAC[BEAL_SEGRE_ZADD_SUBGROUP; BEAL_SEGRE_ZSPAN_SUBGROUP;
      beal_segre_cont; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i = 0` THENL
     [ASM_SMT_TAC[BEAL_SEGRE_ZADD_RIGHT; BEAL_SEGRE_ZSPAN_SUBGROUP;
       BEAL_SEGRE_ZSPAN_INC];
      MP_TAC(ISPECL
       [`R:A ring`; `beal_segre_cont (R:A ring) {i | i < m} (\i. x (i + 1))`;
        `beal_segre_zspan (R:A ring) {(x:num->A) 0}`]
       BEAL_SEGRE_ZADD_LEFT) THEN
      ASM_SIMP_TAC[BEAL_SEGRE_ZSPAN_SUBGROUP; SUBSET; beal_segre_cont] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`R:A ring`; `{i:num | i < m}`; `\i. (x:num->A) (i + 1)`; `i - 1`]
       BEAL_SEGRE_ELT) THEN
      ASM_SMT_TAC[beal_segre_cont]];
    ASM_SMT_TAC[BEAL_SEGRE_ZADD_LE; BEAL_SEGRE_CONT_LE; BEAL_SEGRE_ELT;
      BEAL_SEGRE_ZSPAN_MIN; beal_segre_cont; BEAL_SEGRE_ZSPAN_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two families.                                          *)
(* ------------------------------------------------------------------------- *)

let beal_segre_conv0 = new_definition
 `beal_segre_conv0 (R:A ring) (m:num) (n:num) (x:num->A) (y:num->A)
                   (k:num) =
    ring_sum R {i | i < m}
      (\i. ring_sum R {j | j < n}
             (\j. if i + j = k then ring_mul R (x i) (y j) else ring_0 R))`;;

(* Typing of beal_segre_conv0: the value is in the carrier (for every x, y) *)
let BEAL_SEGRE_CONV0 = prove
 (`!(R:A ring) m n x y k. beal_segre_conv0 R m n x y k IN ring_carrier R`,
  REWRITE_TAC[beal_segre_conv0; RING_SUM]);;

(* The coefficients of Beal/beal_segre_coefficients.ml are a convolution *)
let BEAL_SEGRE_COEFF_CONV0 = prove
 (`!(R:A ring) n x k.
        beal_segre_coeff R n x k =
        beal_segre_conv0 R n n (\i. x (F,i)) (\j. x (T,j)) k`,
  REWRITE_TAC[beal_segre_coeff; beal_segre_conv0]);;

let BEAL_SEGRE_CONV0_COMM = prove
 (`!(R:A ring) m n x y.
        (!i. i < m ==> x i IN ring_carrier R) /\
        (!j. j < n ==> y j IN ring_carrier R)
        ==> beal_segre_conv0 R m n x y = beal_segre_conv0 R n m y x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; beal_segre_conv0] THEN
  X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL
   [`R:A ring`;
    `\(i:num) (j:num).
        if i + j = k then ring_mul (R:A ring) (x i) (y j) else ring_0 R`;
    `{i:num | i < m}`; `{j:num | j < n}`] RING_SUM_SWAP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_MUL; RING_0;
    RING_SUM_EQ; RING_MUL_SYM]);;

let BEAL_SEGRE_FIRST_TERM = prove
 (`!(R:A ring) m n x y.
        (!i. i < m + 1 ==> x i IN ring_carrier R) /\
        (!j. j < n + 1 ==> y j IN ring_carrier R)
        ==> beal_segre_zmul R (beal_segre_zspan R {x 0})
                              (beal_segre_zspan R {y 0}) SUBSET
            beal_segre_cont R (:num)
              (beal_segre_conv0 R (m + 1) (n + 1) x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:num->A) 0 IN ring_carrier R /\ (y:num->A) 0 IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ZSPAN_MUL_ZSPAN; SING_SUBSET; RING_SETMUL_SING] THEN
  MATCH_MP_TAC BEAL_SEGRE_ZSPAN_MIN THEN
  REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_segre_cont; BEAL_SEGRE_ZSPAN_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (R:A ring) (x 0) (y 0) =
    beal_segre_conv0 R (m + 1) (n + 1) x y 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_segre_conv0; ADD_EQ_0] THEN
    SUBGOAL_THEN
     `!i:num. ring_sum (R:A ring) {j | j < n + 1}
               (\j. if i = 0 /\ j = 0 then ring_mul R (x i) (y j)
                    else ring_0 R) =
              if i = 0 then ring_mul R (x 0) (y 0) else ring_0 R`
     (fun th -> REWRITE_TAC[th])
    THENL
     [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i = 0` THEN
      ASM_REWRITE_TAC[RING_SUM_0] THEN
      SUBGOAL_THEN
       `(\j. if j = 0 then ring_mul (R:A ring) (x 0) (y j) else ring_0 R) =
        (\j. if j = 0 then ring_mul R (x 0) (y 0) else ring_0 R)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL;
                     ARITH_RULE `0 < n + 1`]];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL;
                   ARITH_RULE `0 < m + 1`]];
    MATCH_MP_TAC BEAL_SEGRE_ELT THEN REWRITE_TAC[IN_UNIV; BEAL_SEGRE_CONV0]]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the semiring of the Z-submodules: two forms of the laws of      *)
(* Beal/beal_segre_support_submodule.ml and a tactic for equations between   *)
(* products.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_CONTENT_SG_CARRIER = prove
 (`!(R:A ring) M.
        M subgroup_of ring_additive_group R ==> M SUBSET ring_carrier R`,
  SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP]);;

let BEAL_SEGRE_CONTENT_SG_ZERO = prove
 (`!(R:A ring) M.
        M subgroup_of ring_additive_group R ==> {ring_0 R} SUBSET M`,
  SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP; SING_SUBSET]);;

let BEAL_SEGRE_CONTENT_ZMUL_SYM = prove
 (`!(R:A ring) M N.
        M subgroup_of ring_additive_group R /\
        N subgroup_of ring_additive_group R
        ==> beal_segre_zmul R M N = beal_segre_zmul R N M`,
  ASM_SMT_TAC[BEAL_SEGRE_ZMUL_SYM; BEAL_SEGRE_CONTENT_SG_CARRIER]);;

let BEAL_SEGRE_CONTENT_ZMUL_LCOMM = prove
 (`!(R:A ring) M N P.
        M subgroup_of ring_additive_group R /\
        N subgroup_of ring_additive_group R /\
        P subgroup_of ring_additive_group R
        ==> beal_segre_zmul R M (beal_segre_zmul R N P) =
            beal_segre_zmul R N (beal_segre_zmul R M P)`,
  ASM_SMT_TAC[BEAL_SEGRE_ZMUL_ASSOC; BEAL_SEGRE_CONTENT_ZMUL_SYM]);;

(* the subgroup theorem of a term built from spans, contents, products,      *)
(* powers, sums and from subgroups among the assumptions asl                 *)
let beal_segre_content_sg asl =
  let rec sg tm =
    let hd,args = strip_comb tm in
    let name = try fst(dest_const hd) with Failure _ -> "" in
    if name = "beal_segre_zmul" && length args = 3
    then ISPECL args BEAL_SEGRE_ZMUL_SUBGROUP
    else if name = "beal_segre_zpow" && length args = 3
    then ISPECL args BEAL_SEGRE_ZPOW_SUBGROUP
    else if name = "beal_segre_zspan" && length args = 2
    then ISPECL args BEAL_SEGRE_ZSPAN_SUBGROUP
    else if name = "beal_segre_cont" && length args = 3
    then let th = ISPECL args beal_segre_cont in
         let th' = sg (rand(concl th)) in
         EQ_MP (SYM(AP_THM (AP_TERM (rator(rator(concl th'))) th)
                           (rand(concl th')))) th'
    else if name = "ring_setadd" && length args = 3
    then MATCH_MP (ISPECL args BEAL_SEGRE_ZADD_SUBGROUP)
                  (CONJ (sg (el 1 args)) (sg (el 2 args)))
    else
      snd(find (fun (_,th) ->
        let c = concl th in
        try fst(dest_const(rator(rator c))) = "subgroup_of" &&
            aconv (rand(rator c)) tm
        with Failure _ -> false) asl) in
  sg;;

(* proves an equation between two products of the same factors *)
let (beal_segre_content_ac_tac:tactic) =
  let is_zmul tm =
    let hd,args = strip_comb tm in
    (try fst(dest_const hd) = "beal_segre_zmul" with Failure _ -> false) &&
    length args = 3 in
  fun (asl,w) ->
    let sg = beal_segre_content_sg asl in
    let l,r = dest_eq w in
    let zr = rator(rator(if is_zmul l then l else r)) in
    let rr = rand zr in
    let mk a b = mk_comb(mk_comb(zr,a),b) in
    let rec insert a lst =
      if is_zmul lst then
        let b = lhand lst and l' = rand lst in
        if compare b a < 0 then
          let th1 = MP (ISPECL [rr;a;b;l'] BEAL_SEGRE_CONTENT_ZMUL_LCOMM)
                       (CONJ (sg a) (CONJ (sg b) (sg l'))) in
          let th2 = insert a l' in
          TRANS th1 (AP_TERM (mk_comb(zr,b)) th2)
        else REFL (mk a lst)
      else if compare lst a < 0 then
        MP (ISPECL [rr;a;lst] BEAL_SEGRE_CONTENT_ZMUL_SYM)
           (CONJ (sg a) (sg lst))
      else REFL (mk a lst) in
    let rec merge x y =
      if is_zmul x then
        let a = lhand x and x' = rand x in
        let th1 = MP (ISPECL [rr;a;x';y] BEAL_SEGRE_ZMUL_ASSOC)
                     (CONJ (sg a) (CONJ (sg x') (sg y))) in
        let th2 = merge x' y in
        let th3 = AP_TERM (mk_comb(zr,a)) th2 in
        let th4 = insert a (rand(concl th2)) in
        TRANS th1 (TRANS th3 th4)
      else insert x y in
    let rec canon tm =
      if is_zmul tm then
        let thx = canon (lhand tm) and thy = canon (rand tm) in
        let th1 = MK_COMB(AP_TERM zr thx,thy) in
        TRANS th1 (merge (rand(concl thx)) (rand(concl thy)))
      else REFL tm in
    let thl = canon l and thr = canon r in
    ACCEPT_TAC (TRANS thl (SYM thr)) (asl,w);;

(* replace the left-hand side of an inclusion by a rearranged product *)
let beal_segre_content_lhs_tac t : tactic =
  fun (asl,w) ->
    (SUBGOAL_THEN (mk_eq(lhand w,t)) SUBST1_TAC THENL
      [beal_segre_content_ac_tac; ALL_TAC]) (asl,w);;

let beal_segre_content_rhs_tac t : tactic =
  fun (asl,w) ->
    (SUBGOAL_THEN (mk_eq(rand w,t)) SUBST1_TAC THENL
      [beal_segre_content_ac_tac; ALL_TAC]) (asl,w);;

let BEAL_SEGRE_CONTENT_CONT_SUBGROUP = prove
 (`!(R:A ring) (J:B->bool) x.
        beal_segre_cont R J x subgroup_of ring_additive_group R`,
  REWRITE_TAC[beal_segre_cont; BEAL_SEGRE_ZSPAN_SUBGROUP]);;

let BEAL_SEGRE_TAIL = prove
 (`!(R:A ring) m n x y.
        (!i. i < m + 1 ==> x i IN ring_carrier R) /\
        (!j. j < n ==> y j IN ring_carrier R)
        ==> beal_segre_cont R (:num)
              (beal_segre_conv0 R m n (\i. x (i + 1)) y) SUBSET
            ring_setadd R
              (beal_segre_cont R (:num) (beal_segre_conv0 R (m + 1) n x y))
              (beal_segre_zmul R (beal_segre_zspan R {x 0})
                                 (beal_segre_cont R {j | j < n} y))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `M = beal_segre_cont (R:A ring) (:num)
          (beal_segre_conv0 R (m + 1) n x y)` THEN
  ABBREV_TAC
   `N = beal_segre_zmul (R:A ring) (beal_segre_zspan R {x 0})
                        (beal_segre_cont R {j:num | j < n} y)` THEN
  SUBGOAL_THEN
   `(M:A->bool) subgroup_of ring_additive_group R /\
    (N:A->bool) subgroup_of ring_additive_group R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_segre_cont; BEAL_SEGRE_ZSPAN_SUBGROUP;
     BEAL_SEGRE_ZMUL_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_ZADD_SUBGROUP) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_ZADD_LEFT) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_ZADD_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `S' = ring_setadd (R:A ring) M N` THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SEGRE_CONT_LE THEN ASM_REWRITE_TAC[IN_UNIV] THEN
  X_GEN_TAC `k:num` THEN
  ABBREV_TAC
   `c = ring_sum (R:A ring) {j | j < n}
          (\j. if j = k + 1 then ring_mul R (x 0) (y j) else ring_0 R)` THEN
  SUBGOAL_THEN `(c:A) IN N` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    SUBGOAL_THEN
     `(\j. if j = k + 1 then ring_mul (R:A ring) (x 0) (y j) else ring_0 R) =
      (\j. if j = k + 1 then ring_mul R (x 0) (y (k + 1)) else ring_0 R)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SMT_TAC[BEAL_SEGRE_ZMUL_IN;
      beal_segre_cont; BEAL_SEGRE_ZSPAN_SUBSET_CARRIER; BEAL_SEGRE_ZSPAN_INC;
      IN_IMAGE; BEAL_SEGRE_CONTENT_SG_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_segre_conv0 (R:A ring) m n (\i. x (i + 1)) y k =
    ring_sub R (beal_segre_conv0 R (m + 1) n x y (k + 1)) c`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `beal_segre_conv0 (R:A ring) (m + 1) n x y (k + 1) =
      ring_add R c (beal_segre_conv0 R m n (\i. x (i + 1)) y k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_segre_conv0] THEN
      SUBST1_TAC(ARITH_RULE `m + 1 = 1 + m`) THEN
      REWRITE_TAC[RING_SUM_NUMSEG_LT_ADD] THEN BINOP_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) (prove
         (`!(R:A ring) f. f 0 IN ring_carrier R
                          ==> ring_sum R {i | i < 1} f = f 0`,
          REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[num_CONV `1`; RING_SUM_CLAUSES_NUMSEG_LT;
            RING_ADD_LZERO])) o lhand o snd) THEN
        REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[ADD_CLAUSES];
        ASM_SMT_TAC[RING_SUM_EQ]];
      ALL_TAC] THEN
    MATCH_MP_TAC(prove
     (`!(R:A ring) c v.
          c IN ring_carrier R /\ v IN ring_carrier R
          ==> v = ring_sub R (ring_add R c v) c`,
      REPEAT STRIP_TAC THEN RING_TAC)) THEN
    ASM_SMT_TAC[BEAL_SEGRE_CONV0; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (R:A ring)`; `S':A->bool`;
    `beal_segre_conv0 (R:A ring) (m + 1) n x y (k + 1)`; `c:A`]
   IN_SUBGROUP_DIV) THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[BEAL_SEGRE_ELT; BEAL_SEGRE_CONV0]);;

(* ------------------------------------------------------------------------- *)
(* The extraction, in the semiring of the Z-submodules.                      *)
(* ------------------------------------------------------------------------- *)

(* An inclusion of idempotent commutative semirings, for the Z-submodules *)
let BEAL_SEGRE_EXPAND = prove
 (`!(R:A ring) a A A' k.
        a subgroup_of ring_additive_group R /\
        A' subgroup_of ring_additive_group R /\
        A = ring_setadd R A' a
        ==> beal_segre_zpow R A (k + 1) SUBSET
            ring_setadd R (beal_segre_zpow R A' (k + 1))
                          (beal_segre_zmul R a (beal_segre_zpow R A k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(A:A->bool) subgroup_of ring_additive_group R /\ A' SUBSET A /\
    a SUBSET A /\ A SUBSET ring_setadd R A' a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SEGRE_ZADD_SUBGROUP; BEAL_SEGRE_ZADD_LEFT;
                 BEAL_SEGRE_ZADD_RIGHT; SUBSET_REFL];
    ALL_TAC] THEN
  UNDISCH_THEN `(A:A->bool) = ring_setadd R A' a` (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!M. M subgroup_of ring_additive_group (R:A ring)
        ==> M SUBSET ring_carrier R`
  (LABEL_TAC "car") THENL
   [SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. M subgroup_of ring_additive_group (R:A ring)
        ==> beal_segre_zmul R M (beal_segre_zspan R {ring_1 R}) = M`
  (LABEL_TAC "rid") THENL
   [ASM_SMT_TAC[BEAL_SEGRE_ZMUL_SYM; BEAL_SEGRE_ZSPAN_SUBSET_CARRIER;
     BEAL_SEGRE_ZMUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1] THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[beal_segre_zpow]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_segre_zpow (R:A ring) A (SUC (SUC k)) =
    beal_segre_zmul R A (beal_segre_zpow R A (SUC k)) /\
    beal_segre_zpow R A' (SUC (SUC k)) =
    beal_segre_zmul R A' (beal_segre_zpow R A' (SUC k))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REWRITE_TAC[beal_segre_zpow]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `A:A->bool`; `SUC k`]
    BEAL_SEGRE_ZPOW_SUBGROUP) THEN
  MP_TAC(ISPECL [`R:A ring`; `A':A->bool`; `SUC k`]
    BEAL_SEGRE_ZPOW_SUBGROUP) THEN
  MP_TAC(ISPECL [`R:A ring`; `A:A->bool`; `k:num`]
    BEAL_SEGRE_ZPOW_SUBGROUP) THEN
  ABBREV_TAC `Q = beal_segre_zpow (R:A ring) A k` THEN
  ABBREV_TAC `P = beal_segre_zpow (R:A ring) A (SUC k)` THEN
  ABBREV_TAC `P' = beal_segre_zpow (R:A ring) A' (SUC k)` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `T' = ring_setadd (R:A ring) (beal_segre_zmul R A' P')
                               (beal_segre_zmul R a P)` THEN
  SUBGOAL_THEN `(T':A->bool) subgroup_of ring_additive_group R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_ZADD_SUBGROUP; BEAL_SEGRE_ZMUL_SUBGROUP];
    ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS `beal_segre_zmul (R:A ring) P (ring_setadd R A' a)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_ZMUL_SYM; BEAL_SEGRE_ZMUL_MONO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ZMUL_LDISTRIB] THEN
  MATCH_MP_TAC BEAL_SEGRE_ZADD_LE THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [TRANS_TAC SUBSET_TRANS `beal_segre_zmul (R:A ring) A' (ring_setadd R P'
      (beal_segre_zmul R a Q))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SEGRE_ZMUL_SYM; BEAL_SEGRE_ZMUL_MONO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_SEGRE_ZMUL_LDISTRIB; BEAL_SEGRE_ZMUL_SUBGROUP] THEN
    EXPAND_TAC "T'" THEN MATCH_MP_TAC RING_SETADD_MONO THEN
    ASM_SMT_TAC[BEAL_SEGRE_ZMUL_ASSOC; BEAL_SEGRE_ZMUL_SYM;
      BEAL_SEGRE_ZMUL_MONO; beal_segre_zpow];
    ASM_SMT_TAC[BEAL_SEGRE_ZMUL_SYM; BEAL_SEGRE_ZADD_RIGHT;
      BEAL_SEGRE_ZMUL_SUBGROUP]]);;

(* An inclusion of idempotent commutative semirings, for the Z-submodules *)
let BEAL_SEGRE_STEP = prove
 (`!(R:A ring) n A A' B B' C a b.
        A' subgroup_of ring_additive_group R /\
        B' subgroup_of ring_additive_group R /\
        C subgroup_of ring_additive_group R /\
        a subgroup_of ring_additive_group R /\
        b subgroup_of ring_additive_group R /\
        A = ring_setadd R A' a /\ B = ring_setadd R B' b /\
        beal_segre_zmul R a b SUBSET C /\
        beal_segre_zmul R (beal_segre_zpow R A' (n + 1 + 1)) B SUBSET
        beal_segre_zmul R (beal_segre_zpow R A' (n + 1))
                          (ring_setadd R C (beal_segre_zmul R a B)) /\
        beal_segre_zmul R (beal_segre_zpow R A (n + 1)) B' SUBSET
        beal_segre_zmul R (beal_segre_zpow R A n)
                          (ring_setadd R C (beal_segre_zmul R b A))
        ==> beal_segre_zmul R (beal_segre_zpow R A (n + 1 + 1)) B SUBSET
            beal_segre_zmul R (beal_segre_zpow R A (n + 1)) C`,
  let zm x y = mk_comb(mk_comb(`beal_segre_zmul (R:A ring)`,x),y)
  and sa x y = mk_comb(mk_comb(`ring_setadd (R:A ring)`,x),y)
  and rt = `R:A ring` and at = `A:A->bool` and bt = `B:A->bool`
  and ct = `C:A->bool` and a' = `a:A->bool` and b' = `b:A->bool`
  and bp = `B':A->bool`
  and p0 = `beal_segre_zpow (R:A ring) A n`
  and p1 = `beal_segre_zpow (R:A ring) A (n + 1)`
  and q1 = `beal_segre_zpow (R:A ring) A' (n + 1)`
  and q2 = `beal_segre_zpow (R:A ring) A' ((n + 1) + 1)` in
  let sgs = [BEAL_SEGRE_ZMUL_SUBGROUP; BEAL_SEGRE_ZPOW_SUBGROUP] in
  let mono = MATCH_MP_TAC BEAL_SEGRE_ZMUL_MONO THEN
             ASM_REWRITE_TAC[SUBSET_REFL] in
  let dist x y z =
    MP_TAC(ISPECL [rt;x;y;z] BEAL_SEGRE_ZMUL_LDISTRIB) THEN
    ASM_REWRITE_TAC sgs THEN DISCH_THEN SUBST1_TAC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `n + 1 + 1 = (n + 1) + 1`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(A:A->bool) subgroup_of ring_additive_group R /\ A' SUBSET A /\
    a SUBSET A /\ B subgroup_of ring_additive_group R /\
    B SUBSET ring_setadd R B' b /\
    beal_segre_zpow R A ((n + 1) + 1) SUBSET
    ring_setadd R (beal_segre_zpow R A' ((n + 1) + 1))
                  (beal_segre_zmul R a (beal_segre_zpow R A (n + 1)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_ZADD_SUBGROUP; BEAL_SEGRE_ZADD_LEFT;
     BEAL_SEGRE_ZADD_RIGHT; BEAL_SEGRE_EXPAND];
    ALL_TAC] THEN
  UNDISCH_THEN `(A:A->bool) = ring_setadd R A' a` (K ALL_TAC) THEN
  UNDISCH_THEN `(B:A->bool) = ring_setadd R B' b` (K ALL_TAC) THEN
  SUBGOAL_THEN (mk_binary "SUBSET" (zm p1 (zm a' bt),zm p1 ct))
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS (zm p1 (zm a' (sa bp b'))) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SEGRE_ZMUL_MONO];
      ALL_TAC] THEN
    dist a' bp b' THEN dist p1 (zm a' bp) (zm a' b') THEN
    MATCH_MP_TAC BEAL_SEGRE_ZADD_LE THEN REWRITE_TAC sgs THEN
    CONJ_TAC THENL [ALL_TAC; mono] THEN
    beal_segre_content_lhs_tac (zm a' (zm p1 bp)) THEN
    TRANS_TAC SUBSET_TRANS (zm a' (zm p0 (sa ct (zm b' at)))) THEN
    CONJ_TAC THENL [mono; ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(p1,zm at p0)) SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD1; beal_segre_zpow]; ALL_TAC] THEN
    beal_segre_content_lhs_tac (zm p0 (zm a' (sa ct (zm b' at)))) THEN
    beal_segre_content_rhs_tac (zm p0 (zm at ct)) THEN
    MATCH_MP_TAC BEAL_SEGRE_ZMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
    dist a' ct (zm b' at) THEN
    MATCH_MP_TAC BEAL_SEGRE_ZADD_LE THEN REWRITE_TAC sgs THEN
    CONJ_TAC THENL [mono; ALL_TAC] THEN
    beal_segre_content_lhs_tac (zm at (zm a' b')) THEN mono;
    ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS (zm (sa q2 (zm a' p1)) bt) THEN CONJ_TAC THENL
   [mono; ALL_TAC] THEN
  MP_TAC(ISPECL [rt; sa q2 (zm a' p1); bt] BEAL_SEGRE_CONTENT_ZMUL_SYM) THEN
  ASM_SIMP_TAC(BEAL_SEGRE_ZADD_SUBGROUP::sgs) THEN
  DISCH_THEN SUBST1_TAC THEN
  dist bt q2 (zm a' p1) THEN
  MATCH_MP_TAC BEAL_SEGRE_ZADD_LE THEN REWRITE_TAC sgs THEN CONJ_TAC THENL
   [beal_segre_content_lhs_tac (zm q2 bt) THEN
    TRANS_TAC SUBSET_TRANS (zm q1 (sa ct (zm a' bt))) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS (zm p1 (sa ct (zm a' bt))) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SEGRE_ZMUL_MONO; BEAL_SEGRE_ZPOW_MONO];
      ALL_TAC] THEN
    dist p1 ct (zm a' bt) THEN
    MATCH_MP_TAC BEAL_SEGRE_ZADD_LE THEN
    ASM_REWRITE_TAC(SUBSET_REFL::sgs);
    beal_segre_content_lhs_tac (zm p1 (zm a' bt)) THEN ASM_REWRITE_TAC[]]);;

let BEAL_SEGRE_EXTRACT = prove
 (`!(R:A ring) m n x y.
        (!i. i < m ==> x i IN ring_carrier R) /\
        (!j. j < n ==> y j IN ring_carrier R)
        ==> beal_segre_zmul R
              (beal_segre_zpow R (beal_segre_cont R {i | i < m} x) (n + 1))
              (beal_segre_cont R {j | j < n} y) SUBSET
            beal_segre_zmul R
              (beal_segre_zpow R (beal_segre_cont R {i | i < m} x) n)
              (beal_segre_cont R (:num) (beal_segre_conv0 R m n x y))`,
  let zero_tac =
    SIMP_TAC[BEAL_SEGRE_ZMUL_LZERO; BEAL_SEGRE_CONTENT_SG_CARRIER;
             BEAL_SEGRE_ZPOW_SUBGROUP; BEAL_SEGRE_CONTENT_CONT_SUBGROUP] THEN
    MATCH_MP_TAC BEAL_SEGRE_CONTENT_SG_ZERO THEN
    REWRITE_TAC[BEAL_SEGRE_ZMUL_SUBGROUP] in
  GEN_TAC THEN MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_SEGRE_CONT_ZERO; GSYM ADD1;
      CONJUNCT2 beal_segre_zpow] THEN zero_tac;
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN(LABEL_TAC "ihm") THEN
  REWRITE_TAC[ADD1] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `x:num->A` THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [X_GEN_TAC `y:num->A` THEN STRIP_TAC THEN
    REWRITE_TAC[BEAL_SEGRE_CONT_ZERO] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_SEGRE_ZMUL_SYM o lhand o snd) THEN
    SIMP_TAC[SING_SUBSET; RING_0; BEAL_SEGRE_CONTENT_SG_CARRIER;
             BEAL_SEGRE_ZPOW_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN zero_tac;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ihn") THEN
  REWRITE_TAC[ADD1] THEN X_GEN_TAC `y:num->A` THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[ARITH_RULE `n + 1 + 1 = (n + 1) + 1`] (ISPECL
   [`R:A ring`; `n:num`;
    `beal_segre_cont (R:A ring) {i:num | i < m + 1} x`;
    `beal_segre_cont (R:A ring) {i:num | i < m} (\i. x (i + 1))`;
    `beal_segre_cont (R:A ring) {j:num | j < n + 1} y`;
    `beal_segre_cont (R:A ring) {j:num | j < n} (\j. y (j + 1))`;
    `beal_segre_cont (R:A ring) (:num)
       (beal_segre_conv0 R (m + 1) (n + 1) x y)`;
    `beal_segre_zspan (R:A ring) {x 0}`;
    `beal_segre_zspan (R:A ring) {y 0}`] BEAL_SEGRE_STEP)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[BEAL_SEGRE_CONTENT_CONT_SUBGROUP; BEAL_SEGRE_ZSPAN_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_CONT_SUCC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_SEGRE_CONT_SUCC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_SEGRE_FIRST_TERM THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[SUBSET_TRANS; BEAL_SEGRE_ZMUL_MONO; BEAL_SEGRE_TAIL];
    ASM_SMT_TAC[SUBSET_TRANS; BEAL_SEGRE_ZMUL_MONO; BEAL_SEGRE_CONV0_COMM;
      BEAL_SEGRE_TAIL]]);;

(* An inclusion of idempotent commutative semirings, for the Z-submodules *)
let BEAL_SEGRE_EXTRACT_ALL = prove
 (`!(R:A ring) n A B C c D i j d.
        A subgroup_of ring_additive_group R /\
        B subgroup_of ring_additive_group R /\
        C subgroup_of ring_additive_group R /\
        c subgroup_of ring_additive_group R /\
        D subgroup_of ring_additive_group R /\
        beal_segre_zmul R (beal_segre_zpow R A (n + 1)) B SUBSET
        beal_segre_zmul R (beal_segre_zpow R A n) C /\
        A SUBSET D /\ B SUBSET D /\ beal_segre_zmul R c C SUBSET D /\
        beal_segre_zspan R {ring_1 R} SUBSET D /\
        beal_segre_zmul R D D SUBSET D /\
        d <= MIN (i - n) j
        ==> beal_segre_zmul R (beal_segre_zpow R c d)
              (beal_segre_zmul R (beal_segre_zpow R A i)
                                 (beal_segre_zpow R B j)) SUBSET D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!M l. M SUBSET D ==> beal_segre_zpow (R:A ring) M l SUBSET D`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[beal_segre_zpow] THEN
    TRANS_TAC SUBSET_TRANS `beal_segre_zmul (R:A ring) D D` THEN
    ASM_SMT_TAC[BEAL_SEGRE_ZMUL_MONO];
    ALL_TAC] THEN
  UNDISCH_TAC `d <= MIN (i - n) j` THEN
  SUBGOAL_THEN
   `!d i j. d <= i - n /\ d <= j
            ==> beal_segre_zmul R (beal_segre_zpow R c d)
                  (beal_segre_zmul R (beal_segre_zpow R A i)
                                     (beal_segre_zpow (R:A ring) B j))
                SUBSET D`
   (fun th -> DISCH_TAC THEN MATCH_MP_TAC th THEN POP_ASSUM MP_TAC THEN
              REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC) THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN SIMP_TAC[CONJUNCT1 beal_segre_zpow;
      BEAL_SEGRE_ZMUL_LID; BEAL_SEGRE_ZMUL_SUBGROUP] THEN
    TRANS_TAC SUBSET_TRANS `beal_segre_zmul (R:A ring) D D` THEN
    ASM_SMT_TAC[BEAL_SEGRE_ZMUL_MONO];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?u v. i = (n + 1) + u /\ j = 1 + v /\ d <= (n + u) - n /\ d <= v`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i - (n + 1)`; `j - 1`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n + u:num`; `v:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:A ring`; `A:A->bool`; `n + 1`; `u:num`]
    BEAL_SEGRE_ZPOW_ADD) THEN
  MP_TAC(ISPECL [`R:A ring`; `A:A->bool`; `n:num`; `u:num`]
    BEAL_SEGRE_ZPOW_ADD) THEN
  MP_TAC(ISPECL [`R:A ring`; `B:A->bool`; `1`; `v:num`]
    BEAL_SEGRE_ZPOW_ADD) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ZPOW_1] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[CONJUNCT2 beal_segre_zpow] THEN DISCH_TAC THEN
  beal_segre_content_lhs_tac
   `beal_segre_zmul (R:A ring)
      (beal_segre_zmul R (beal_segre_zpow R A (n + 1)) B)
      (beal_segre_zmul R c
         (beal_segre_zmul R (beal_segre_zpow R c d)
            (beal_segre_zmul R (beal_segre_zpow R A u)
                               (beal_segre_zpow R B v))))` THEN
  TRANS_TAC SUBSET_TRANS
   `beal_segre_zmul (R:A ring)
      (beal_segre_zmul R (beal_segre_zpow R A n) C)
      (beal_segre_zmul R c
         (beal_segre_zmul R (beal_segre_zpow R c d)
            (beal_segre_zmul R (beal_segre_zpow R A u)
                               (beal_segre_zpow R B v))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_ZMUL_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  beal_segre_content_lhs_tac
   `beal_segre_zmul (R:A ring)
      (beal_segre_zmul R (beal_segre_zpow R c d)
         (beal_segre_zmul R
            (beal_segre_zmul R (beal_segre_zpow R A n)
                               (beal_segre_zpow R A u))
            (beal_segre_zpow R B v)))
      (beal_segre_zmul R c C)` THEN
  TRANS_TAC SUBSET_TRANS `beal_segre_zmul (R:A ring) D D` THEN
  ASM_SMT_TAC[BEAL_SEGRE_ZMUL_MONO]);;

let BEAL_SEGRE_MONOMIAL = prove
 (`!(R:A ring) n (x:num->A) k t.
        (!i. i < n ==> x i IN ring_carrier R) /\ t SUBSET {i | i < n}
        ==> ring_product R t (\i. ring_pow R (x i) (k i)) IN
            beal_segre_zpow R (beal_segre_cont R {i | i < n} x)
                            (nsum t (\i. k i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `C = beal_segre_cont (R:A ring) {i:num | i < n} x` THEN
  SUBGOAL_THEN `FINITE (t:num->bool)` MP_TAC THENL
   [ASM_SIMP_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  UNDISCH_TAC `(t:num->bool) SUBSET {i | i < n}` THEN
  REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  REWRITE_TAC[GSYM IMP_IMP] THEN SPEC_TAC(`t:num->bool`,`t:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; beal_segre_zpow;
     BEAL_SEGRE_ZSPAN_INC; RING_1];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; BEAL_SEGRE_ZPOW_ADD;
    BEAL_SEGRE_ZMUL_IN; BEAL_SEGRE_ZPOW_IN; BEAL_SEGRE_ZPOW_SUBGROUP;
    subgroup_of; RING_ADDITIVE_GROUP; beal_segre_cont;
      BEAL_SEGRE_ZSPAN_SUBGROUP; BEAL_SEGRE_ELT]);;

(* ------------------------------------------------------------------------- *)
(* The synthesis.                                                            *)
(* ------------------------------------------------------------------------- *)

(* If a subring contains the input coordinates and all coefficients of       *)
(* their convolution paid at a bonus factor r, it contains each monomial     *)
(* with many copies of that bonus                                            *)
let BEAL_SEGRE_SYNTHESIZE = prove
 (`!(R:A ring) D n x r k d.
        D subring_of R /\
        (!b i. i < n ==> x (b,i) IN D) /\
        r IN ring_carrier R /\
        (!i. i < 2 * n - 1 ==> ring_mul R r (beal_segre_coeff R n x i) IN D) /\
        d <= MIN (nsum {i | i < n} (\i. k (F,i)) - n)
                 (nsum {i | i < n} (\i. k (T,i)))
        ==> ring_mul R (ring_pow R r d)
              (ring_product R {z | SND z < n}
                 (\z. ring_pow R (x z) (k z))) IN D`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `(D:A->bool) subgroup_of ring_additive_group R`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b i. i < n ==> (x:bool#num->A) (b,i) IN ring_carrier R`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `A = beal_segre_cont (R:A ring) {i:num | i < n} (\i. x (F,i))` THEN
  ABBREV_TAC
   `B = beal_segre_cont (R:A ring) {i:num | i < n} (\i. x (T,i))` THEN
  ABBREV_TAC
   `C = beal_segre_cont (R:A ring) (:num)
          (beal_segre_conv0 R n n (\i. x (F,i)) (\j. x (T,j)))` THEN
  ABBREV_TAC `c = beal_segre_zspan (R:A ring) {r}` THEN
  MP_TAC(ISPECL
   [`R:A ring`; `n:num`; `A:A->bool`; `B:A->bool`; `C:A->bool`;
    `c:A->bool`; `D:A->bool`;
    `nsum {i:num | i < n} (\i. (k:bool#num->num) (F,i))`;
    `nsum {i:num | i < n} (\i. (k:bool#num->num) (T,i))`; `d:num`]
   BEAL_SEGRE_EXTRACT_ALL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "A" THEN REWRITE_TAC[BEAL_SEGRE_CONTENT_CONT_SUBGROUP];
      EXPAND_TAC "B" THEN REWRITE_TAC[BEAL_SEGRE_CONTENT_CONT_SUBGROUP];
      EXPAND_TAC "C" THEN REWRITE_TAC[BEAL_SEGRE_CONTENT_CONT_SUBGROUP];
      EXPAND_TAC "c" THEN REWRITE_TAC[BEAL_SEGRE_ZSPAN_SUBGROUP];
      ASM_SMT_TAC[BEAL_SEGRE_EXTRACT];
      ASM_SMT_TAC[BEAL_SEGRE_CONT_LE];
      ASM_SMT_TAC[BEAL_SEGRE_CONT_LE];
      MATCH_MP_TAC BEAL_SEGRE_ZMUL_LE THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["c"; "C"] THEN REWRITE_TAC[beal_segre_cont] THEN
      MATCH_MP_TAC BEAL_SEGRE_ZSPAN_MUL_LE THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV;
        BEAL_SEGRE_CONV0; IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM;
        FORALL_UNWIND_THM2] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[GSYM BEAL_SEGRE_COEFF_CONV0] THEN
      ASM_SMT_TAC[BEAL_SEGRE_COEFF_OF_GE; RING_MUL_RZERO];
      MATCH_MP_TAC BEAL_SEGRE_ZSPAN_MIN THEN ASM_REWRITE_TAC[SING_SUBSET];
      MATCH_MP_TAC BEAL_SEGRE_ZMUL_LE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_product R {z:bool#num | SND z < n} (\z. ring_pow R (x z) (k z)) =
    ring_mul (R:A ring)
      (ring_product R {i:num | i < n} (\i. ring_pow R (x (F,i)) (k (F,i))))
      (ring_product R {i:num | i < n} (\i. ring_pow R (x (T,i)) (k (T,i))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `{z:bool#num | SND z < n} =
      IMAGE (\i. (F,i)) {i:num | i < n} UNION
      IMAGE (\i. (T,i)) {i:num | i < n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_IMAGE;
                  IN_ELIM_THM; PAIR_EQ] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      ASM_SMT_TAC[DISJOINT; IN_IMAGE];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RING_PRODUCT_IMAGE; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SEGRE_ZMUL_IN THEN
  SIMP_TAC[BEAL_SEGRE_CONTENT_SG_CARRIER; BEAL_SEGRE_ZPOW_SUBGROUP;
           BEAL_SEGRE_ZMUL_SUBGROUP] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_ZPOW_IN; BEAL_SEGRE_ZSPAN_SUBGROUP;
     BEAL_SEGRE_ZSPAN_INC];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SEGRE_ZMUL_IN THEN
  SIMP_TAC[BEAL_SEGRE_CONTENT_SG_CARRIER; BEAL_SEGRE_ZPOW_SUBGROUP] THEN
  MAP_EVERY EXPAND_TAC ["A"; "B"] THEN ASM_SIMP_TAC[BEAL_SEGRE_MONOMIAL;
    SUBSET_REFL]);;

type_invention_error := false;;
