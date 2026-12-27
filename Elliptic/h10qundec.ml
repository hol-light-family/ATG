(* ========================================================================= *)
(* A Sigma-1 calculus for first-order arithmetic, and the Sigma-1 graphs of  *)
(* the codes of the constraint polynomials of the H10(Q) preprint.           *)
(*                                                                           *)
(* The polynomials of the constraints of the OpenAI preprint "Hilbert's      *)
(* tenth problem over the rational numbers" (2026) are defined in            *)
(* h10testpoly.ml. Here their codes (zcode, h10zundec.ml) are shown to be    *)
(* Sigma-1 functions of the codes of their arguments, with tools that do the *)
(* same for other functions and relations.                                   *)
(*                                                                           *)
(* - A Sigma-1 calculus:                                                     *)
(*   - sigma1v R (a Sigma-1 formula defines R), with closure lemmas and      *)
(*     parametrized primitive recursion (primrecp);                          *)
(*   - the tactic SIGMA1V_TAC, which proves sigma1v of relations built       *)
(*     from arithmetic, NPAIR, quantifiers, RTC and known atoms.             *)
(* - Sigma-1 graphs:                                                         *)
(*   - the value polynomial of a term and the renaming of f, by stack        *)
(*     machines (H10_TVP_SIGMA1, H10_ZREN_SIGMA1);                           *)
(*   - the code of each constraint's polynomial (H10_QPT_SIGMA1 to           *)
(*     H10_QREPB_SIGMA1); the powers and the formal logarithm of             *)
(*     precision K are primitive recursions;                                 *)
(*   - the polynomial of a constraint instance and the fold over a list of   *)
(*     instances, for given graphs of their parts (SAF_QC_ABS, SAF_TP_ABS).  *)
(* - Preimages of Sigma-1 sets under a Sigma-1 relation are Sigma-1          *)
(*   (SAG_SIGMA1_COMPOSE).                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 95 of the 108 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/h10zundec.ml";;
needs "Elliptic/h10testpoly.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10qundec_iface = !the_interface;;
let ellport_h10qundec_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sigma-1 relations on valuations; parametrized primitive recursion.        *)
(* ------------------------------------------------------------------------- *)

(* A property of valuations v:num->num is Sigma-1 if some Sigma-1 formula  *)
(* of arithmetic defines it.                                                *)

let sigma1v = new_definition
 `sigma1v (R:(num->num)->bool) <=> ?p. SIGMA 1 p /\ !v. holds v p <=> R v`;;

(* Primitive recursion with a parameter p: f p 0 = e p and                 *)
(* f p (SUC n) = g p n (f p n).                                             *)

let primrecp = define
 `(primrecp (e:num->num) (g:num->num->num->num) p 0 = e p) /\
  (primrecp e g p (SUC n) = g p n (primrecp e g p n))`;;

(* ------------------------------------------------------------------------- *)
(* The Sigma-1 calculus and the tactic SIGMA1V_TAC.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Closure properties of sigma1v.                                            *)
(* ------------------------------------------------------------------------- *)

let SIGMA1V_TERM_EQ = prove
 (`!s t. sigma1v (\v. termval v s = termval v t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v] THEN EXISTS_TAC `s === t` THEN
  REWRITE_TAC[SIGMA; SIGMAPI_CLAUSES; holds]);;

let SIGMA1V_TERM_LT = prove
 (`!s t. sigma1v (\v. termval v s < termval v t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v] THEN EXISTS_TAC `s << t` THEN
  REWRITE_TAC[SIGMA; SIGMAPI_CLAUSES; holds]);;

let SIGMA1V_TERM_LE = prove
 (`!s t. sigma1v (\v. termval v s <= termval v t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v] THEN EXISTS_TAC `s <<= t` THEN
  REWRITE_TAC[SIGMA; SIGMAPI_CLAUSES; holds]);;

let SIGMA1V_CONST = prove
 (`!b. sigma1v (\v. b)`,
  GEN_TAC THEN REWRITE_TAC[sigma1v] THEN BOOL_CASES_TAC `b:bool` THENL
   [EXISTS_TAC `True`; EXISTS_TAC `False`] THEN
  REWRITE_TAC[SIGMA; SIGMAPI_CLAUSES; holds]);;

let SIGMA1V_AND = prove
 (`!R S. sigma1v R /\ sigma1v S ==> sigma1v (\v. R v /\ S v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:form`)
    (X_CHOOSE_TAC `q:form`)) THEN
  EXISTS_TAC `p && q` THEN ASM_REWRITE_TAC[SIGMAPI_CLAUSES; holds]);;

let SIGMA1V_OR = prove
 (`!R S. sigma1v R /\ sigma1v S ==> sigma1v (\v. R v \/ S v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:form`)
    (X_CHOOSE_TAC `q:form`)) THEN
  EXISTS_TAC `p || q` THEN ASM_REWRITE_TAC[SIGMAPI_CLAUSES; holds]);;

let SIGMA1V_EXISTS = prove
 (`!R x. sigma1v R ==> sigma1v (\v. ?a. R ((x |-> a) v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:form`) THEN EXISTS_TAC `?? x p` THEN
  ASM_REWRITE_TAC[SIGMAPI_CLAUSES; holds; ARITH_EQ]);;

let SIGMA1V_BALL = prove
 (`!R x t. sigma1v R /\ ~(x IN FVT t)
          ==> sigma1v (\v. !a. a < termval v t ==> R ((x |-> a) v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:form`) ASSUME_TAC) THEN
  EXISTS_TAC `!!x (ar_V x << t ->> p)` THEN ASM_SIMP_TAC[sigmapi_RULES; holds;
    termval; VALMOD_BASIC; TERMVAL_VALMOD_OTHER]);;

let SIGMA1V_SUBST = prove
 (`!R s. sigma1v R ==> sigma1v (\v. R (\k. termval v (s k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:form`) THEN EXISTS_TAC `formsubst s p` THEN
  ASM_SIMP_TAC[SIGMAPI_FORMSUBST; HOLDS_FORMSUBST; o_DEF]);;

let SIGMA1V_RTC = prove
 (`!R s t. sigma1v (\v. R (v 0) (v 1))
          ==> sigma1v (\v. RTC R (termval v s) (termval v t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:form` STRIP_ASSUME_TAC) THEN
  MP_TAC(INST
   [`\s t. formsubst ((0 |-> s) ((1 |-> t) ar_V)) (p:form)`,
    `R:term->term->form`;
    `R:num->num->bool`,`r:num->num->bool`] ARITH_RTC) THEN
  MP_TAC(INST
   [`\s t. formsubst ((0 |-> s) ((1 |-> t) ar_V)) (p:form)`,
    `R:term->term->form`] SIGMAPI_RTC) THEN
  ASM_SIMP_TAC[SIGMAPI_FORMSUBST; HOLDS_FORMSUBST; o_THM; VALMOD;
               ARITH_EQ] THEN
  ASM_SMT_TAC[]);;

let SIGMA1V_DEFINABLE = prove
 (`!s x. definable_by (SIGMA 1) s <=> sigma1v (\v. v x IN s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[definable_by; sigma1v; SIGMA] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:form` (X_CHOOSE_THEN `y:num`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `formsubst ((y |-> ar_V x) ar_V) p` THEN
    ASM_SIMP_TAC[SIGMAPI_FORMSUBST; HOLDS_FORMSUBST; o_THM; VALMOD_BASIC;
                 termval];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas for SIGMA1V_TAC.                                         *)
(* ------------------------------------------------------------------------- *)

let SAA_RTCP = prove
 (`!R p s t. sigma1v (\v. R (v 0) (v 1) (v 2))
            ==> sigma1v (\v. RTC (R (termval v p)) (termval v s)
                                 (termval v t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma1v; SIGMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:form` STRIP_ASSUME_TAC) THEN
  MP_TAC(INST
   [`\m s t. formsubst ((0 |-> m) ((1 |-> s) ((2 |-> t) ar_V))) (q:form)`,
    `R:term->term->term->form`;
    `R:num->num->num->bool`,`r:num->num->num->bool`]
   ARITH_RTC_PARAMETRIZED) THEN
  MP_TAC(INST
   [`\m s t. formsubst ((0 |-> m) ((1 |-> s) ((2 |-> t) ar_V))) (q:form)`,
    `R:term->term->term->form`] SIGMAPI_RTCP) THEN
  ASM_SIMP_TAC[SIGMAPI_FORMSUBST; HOLDS_FORMSUBST; o_THM; VALMOD;
               ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `arith_rtcp
    (\m s t. formsubst ((0 |-> m) ((1 |-> s) ((2 |-> t) ar_V))) q) p s t` THEN
  ASM_REWRITE_TAC[]);;

let SAA_VALMOD_SAME = prove
 (`!v:num->A x a. (x |-> a) v x = a`,
  REWRITE_TAC[VALMOD_BASIC]);;

let SAA_VALMOD_OTHER = prove
 (`!v:num->A x a k. ~(k = x) ==> (x |-> a) v k = v k`,
  SIMP_TAC[VALMOD]);;

let SAA_LIFT_EQ = prove
 (`!P t:num. P t <=> ?y. y = t /\ P y`,
  MESON_TAC[]);;

let SAA_LIFT_SUB = prove
 (`!P m n. P (m - n) <=> ?y. (m = n + y \/ m < n /\ y = 0) /\ P y`,
  (* arith.ml *)
  MATCH_ACCEPT_TAC SUB_ELIM_THM');;

let SAA_LIFT_DIV = prove
 (`!P m n. P (m DIV n) <=>
           ?y. (n = 0 /\ y = 0 \/ (?r. r < n /\ m = y * n + r)) /\ P y`,
  ASM_SMT_TAC[DIV_UNIQ]);;

let SAA_LIFT_MOD = prove
 (`!P m n. P (m MOD n) <=>
           ?y. (n = 0 /\ y = m \/ y < n /\ (?q. m = q * n + y)) /\ P y`,
  ASM_SMT_TAC[MOD_UNIQ]);;

let SAA_LIFT_COND = prove
 (`!P b x y. P (if b then x else y) <=>
             ?z:num. (b /\ z = x \/ ~b /\ z = y) /\ P z`,
  ASM_SMT_TAC[]);;

let SAA_BALL_LIFT = prove
 (`!P e:num. (!a. a < e ==> P a) <=> ?b. b = e /\ !a. a < b ==> P a`,
  MESON_TAC[]);;

let SAA_EVEN_DELTA = prove
 (`!n. EVEN n <=> ?k. k <= n /\ n = 2 * k`,
  ASM_SMT_TAC[EVEN_EXISTS]);;

let SAA_ODD_DELTA = prove
 (`!n. ODD n <=> ?k. k <= n /\ n = 2 * k + 1`,
  ASM_SMT_TAC[ODD_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* SIGMA1V_RULE and SIGMA1V_TAC.                                             *)
(*                                                                           *)
(* SIGMA1V_RULE ths tm proves |- sigma1v (\v. P) for tm = sigma1v (\v. P),   *)
(* or for the predicate \v. P itself. SIGMA1V_TAC ths proves such a goal,    *)
(* after REPEAT GEN_TAC and discharging antecedents into the assumptions;    *)
(* besides ths it uses the assumptions !x1..xn. sigma1v ... and              *)
(* !x1..xn. termval ... = ... of the goal.                                   *)
(*                                                                           *)
(* The valuation v:num->num occurs in P only as v k, k a numeral. A bound    *)
(* variable a becomes v x for a fresh index x above those of P, through      *)
(* (x |-> a) v and SIGMA1V_EXISTS or SIGMA1V_BALL. Formulas:                 *)
(* - any boolean term without v (SIGMA1V_CONST), conjunctions, disjunctions; *)
(* - ?a. p over num; ?b. p and !b. p over bool (by the two cases);           *)
(* - bounded !a. a < e ==> p and !a. a <= e ==> p, e without a, also with    *)
(*   the antecedents a < e /\ q or ~(a < e /\ q), and prefixes such as       *)
(*   !a b. a < e /\ b < f ==> p (bounds in the order of the quantifiers);    *)
(* - ~p, p ==> q, p <=> q and if b then p else q, where the negated parts    *)
(*   are Delta-0: arithmetic atoms, EVEN, ODD, divides, prime, connectives   *)
(*   and bounded quantifiers (negations are pushed inward);                  *)
(* - =, <, <=, >, >= between num expressions (SIGMA1V_TERM_EQ, _LT, _LE),    *)
(*   and equations of explicit pairs;                                        *)
(* - atoms that match a theorem !x1..xn. sigma1v (\v. A) of the list, where  *)
(*   each v k of A stands for any num expression and each xi for any term    *)
(*   without v (SIGMA1V_SUBST); e.g. sigma1v (\v. R (v 2) (v 0)), or a graph *)
(*   sigma1v (\v. v 3 = f (v 0) (v 1) (v 2));                                *)
(* - RTC R e1 e2 at num (SIGMA1V_RTC), where R is a lambda or has a theorem  *)
(*   as above for R (v 0) (v 1); if R contains v, then R is R0 e with        *)
(*   sigma1v (\v. R0 (v 0) (v 1) (v 2)) (SAA_RTCP), or its v k are tupled    *)
(*   by NPAIR into such a parameter;                                         *)
(* - atoms that match the left side of an equation of the list: that         *)
(*   definition is unfolded (conjunctions are split; recursive equations     *)
(*   terminate only if each unfolding is driven by a constructor);           *)
(* - membership in explicit finite sets {a, b, ..}.                          *)
(* Num expressions:                                                          *)
(* - v k; terms without v (numeral c, TERMVAL_NUMERAL); 0, SUC, +, *, NPAIR  *)
(*   (arith_pair, ARITH_PAIR);                                               *)
(* - f e1 .. en, given a theorem !v s1 .. sn. termval v (F s1 .. sn) =       *)
(*   f (termval v s1) .. (termval v sn); in general its right side is a      *)
(*   pattern in which the si occur only as termval v si;                     *)
(* - lifted to an existential ?y. G /\ A[y] (SAA_LIFT_SUB, _DIV, _MOD,       *)
(*   _COND, _EQ): -, DIV, MOD, if-then-else, and any f with a graph theorem  *)
(*   in the list or in saa_default_atoms (EXP: SAA_EXP_GRAPH);               *)
(* - MAX, MIN and the num equations of the list are unfolded.                *)
(* Not supported: unbounded universal quantifiers, quantifiers over other    *)
(* types, negations of atoms of the list or of RTC, the valuation as an      *)
(* argument (P v) or with a variable index (v n). The lists                  *)
(* saa_default_atoms, saa_default_terms and saa_default_unfolds are used in  *)
(* every call.                                                               *)
(* ------------------------------------------------------------------------- *)

let saa_default_atoms = ref ([]:thm list);;

let saa_default_terms = ref ([]:thm list);;

let saa_default_unfolds =
  ref [divides_DELTA; prime_DELTA; SAA_EVEN_DELTA; SAA_ODD_DELTA; MAX; MIN;
       IN_INSERT; EQF_INTRO(SPEC_ALL NOT_IN_EMPTY)];;

exception Saa_unreif of term;;

let saa_sigma1v_rule_TV_Z = prove(`termval (v:num->num) ar_Z = 0`,
                                  REWRITE_TAC[termval]);;

let saa_sigma1v_rule_TV_V = prove(`!n. termval (v:num->num) (ar_V n) = v n`,
                 REWRITE_TAC[termval]);;

let saa_sigma1v_rule_TV_SUC =
  prove(`!t. termval (v:num->num) (Suc t) = SUC (termval v t)`,
                   REWRITE_TAC[termval]);;

let saa_sigma1v_rule_TV_ADD = prove(`!s t. termval (v:num->num) (s ++++ t) =
                          termval v s + termval v t`,
                   REWRITE_TAC[termval]);;

let saa_sigma1v_rule_TV_MUL = prove(`!s t. termval (v:num->num) (s *** t) =
                          termval v s * termval v t`,
                   REWRITE_TAC[termval]);;

let saa_sigma1v_rule_TV_PAIR =
  prove(`!s t. termval (v:num->num) (arith_pair s t) =
                           NPAIR (termval v s) (termval v t)`,
                    REWRITE_TAC[ARITH_PAIR]);;

let saa_sigma1v_rule_TV_NUM = prove(`!n. termval (v:num->num) (numeral n) = n`,
                   REWRITE_TAC[TERMVAL_NUMERAL]);;

let saa_sigma1v_rule =
  let vv = `v:num->num` and sigma1v_tm = `sigma1v` in
  let pred_ty = `:(num->num)->bool` in
  let num_ty = `:num` and term_ty = `:term` in
  let zero_tm = mk_small_numeral 0 in
  let z_tm = `ar_Z` and vcon_tm = `ar_V` and suc_otm = `Suc`
  and oadd_tm = rator(rator `s ++++ t`) and omul_tm = rator(rator `s *** t`)
  and numeral_tm = `numeral` and pair_otm = `arith_pair` in
  let suc_tm = `SUC` and add_tm = rator(rator `(m:num) + n`)
  and mul_tm = rator(rator `(m:num) * n`) and npair_tm = `NPAIR` in
  let termval_v = `termval (v:num->num)`
  and valmod_t = `(|->):num->term->(num->term)->num->term`
  and fvt_tm = `~((x:num) IN FVT t)` and y_var = `y:num` and q_var = `q:num`
  and x_var = `x:num` and t_var = `t:term` and s_var = `s:term`
  and p_var = `p:term` and sf_var = `s:num->term`
  and r_var = `R:(num->num)->bool` and s2_var = `S:(num->num)->bool`
  and rr_var = `R:num->num->bool` and rr3_var = `R:num->num->num->bool` in
  let const_th = SIGMA1V_CONST
  and and_th = SPEC_ALL SIGMA1V_AND and or_th = SPEC_ALL SIGMA1V_OR
  and ex_th = SPEC_ALL SIGMA1V_EXISTS and ball_th = SPEC_ALL SIGMA1V_BALL
  and subst_th = SPEC_ALL SIGMA1V_SUBST and rtc_th = SPEC_ALL SIGMA1V_RTC
  and rtcp_th = SPEC_ALL SAA_RTCP and teq_th = SPEC_ALL SIGMA1V_TERM_EQ
  and tlt_th = SPEC_ALL SIGMA1V_TERM_LT
  and tle_th = SPEC_ALL SIGMA1V_TERM_LE in
  let vm_same_n = INST_TYPE [num_ty,`:A`] SAA_VALMOD_SAME
  and vm_other_n = INST_TYPE [num_ty,`:A`] SAA_VALMOD_OTHER
  and vm_same_t = INST_TYPE [term_ty,`:A`] SAA_VALMOD_SAME
  and vm_other_t = INST_TYPE [term_ty,`:A`] SAA_VALMOD_OTHER in
  let imp_disj = TAUT `(p ==> q) <=> ~p \/ q`
  and iff_disj = TAUT `(p <=> q) <=> p /\ q \/ ~p /\ ~q`
  and cond_disj = TAUT `(if b then p else q) <=> b /\ p \/ ~b /\ q`
  and not_not = TAUT `~ ~p <=> p`
  and not_and = TAUT `~(p /\ q) <=> ~p \/ ~q`
  and not_or = TAUT `~(p \/ q) <=> ~p /\ ~q`
  and not_imp = TAUT `~(p ==> q) <=> p /\ ~q`
  and not_iff = TAUT `~(p <=> q) <=> p /\ ~q \/ ~p /\ q`
  and not_cond = TAUT `~(if b then p else q) <=> b /\ ~p \/ ~b /\ ~q`
  and nand_imp = TAUT `~(p /\ q) <=> p ==> ~q`
  and not_eq = ARITH_RULE `!m n:num. ~(m = n) <=> m < n \/ n < m`
  and le_suc = ARITH_RULE `!m n:num. m <= n <=> m < SUC n` in
  let saa_fail msg tm =
    failwith ("SIGMA1V_RULE: "^msg^": "^string_of_term tm) in
  let is_numop name tm =
    match tm with
      Comb(Comb(Const(c,_),l),_) -> c = name && type_of l = num_ty
    | _ -> false in
  let is_rtc tm =
    match strip_comb tm with
      Const("RTC",_),[_;e1;_] -> type_of e1 = num_ty
    | _ -> false in
  let is_redex tm = is_comb tm && is_abs(rator tm) in
  (* Largest index k of an occurrence v k; v must occur only so. *)
  let rec vscan tm =
    match tm with
      Var(_,_) -> if tm = vv then saa_fail "v must occur as v k" tm else -1
    | Const(_,_) -> -1
    | Abs(bv,bod) -> if bv = vv then -1 else vscan bod
    | Comb(f,x) ->
        if f = vv then
          if is_numeral x then dest_small_numeral x
          else saa_fail "v must be applied to numerals" tm
        else max (vscan f) (vscan x) in
  let rec vindices tm =
    match tm with
      Comb(f,x) when f = vv -> [dest_small_numeral x]
    | Comb(f,x) -> union (vindices f) (vindices x)
    | Abs(bv,bod) -> if bv = vv then [] else vindices bod
    | _ -> [] in
  (* The pattern of an atom theorem: v k becomes a variable z_k. *)
  let vabstract b =
    let tbl = ref [] in
    let getz k =
      try assoc k !tbl with Failure _ ->
        let z = genvar num_ty in (tbl := (k,z)::(!tbl); z) in
    let rec go tm =
      match tm with
        Comb(f,x) when f = vv ->
          if is_numeral x then getz (dest_small_numeral x)
          else failwith "vabstract"
      | Comb(f,x) -> mk_comb(go f,go x)
      | Abs(bv,bod) -> if bv = vv then tm else mk_abs(bv,go bod)
      | _ -> if tm = vv then failwith "vabstract" else tm in
    let p = go b in p,!tbl in
  (* Specialize outer universals to fresh variables; return the theorem  *)
  (* and the variables that may be instantiated.                        *)
  let spec_inst th =
    let hfs = freesl(hyp th) in
    let rec go th avoid acc =
      if is_forall(concl th) then
        let x = fst(dest_forall(concl th)) in
        let x' = variant avoid x in
        go (SPEC x' th) (x'::avoid) (x'::acc)
      else th,acc in
    let th',vs = go th (hfs @ frees(concl th)) [] in
    th',vs @ subtract (frees(concl th)) hfs in
  let classify ths aths =
    let rec add th (atoms,exacts,terms,unfs as acc) =
      let th1,ivs = spec_inst th in
      let c = concl th1 in
      if is_conj c then itlist add (CONJUNCTS th1) acc
      else if is_comb c && rator c = sigma1v_tm then
        try let w,_ = dest_abs(rand c) in
            if type_of w <> type_of vv then failwith "classify" else
            let th2 = if w = vv then th1
                      else CONV_RULE (RAND_CONV (ALPHA_CONV vv)) th1 in
            let pat,kz = vabstract(body(rand(concl th2))) in
            let lcs = subtract (frees pat) (map snd kz @ ivs) in
            (th2,pat,kz,lcs)::atoms,exacts,terms,unfs
        with Failure _ -> atoms,th::exacts,terms,unfs
      else if is_eq c then
        let l,r = dest_eq c in
        if is_comb l && is_comb(rator l) &&
           is_const(rator(rator l)) &&
           fst(dest_const(rator(rator l))) = "termval" then
          let w = rand(rator l) and lt = rand l in
          if not(is_var w && mem w ivs) then
            failwith ("SIGMA1V_RULE: bad termval theorem: "^string_of_thm th)
          else
          let svs = filter (fun x -> type_of x = term_ty && mem x ivs)
                           (frees lt) in
          let zs = map (fun s -> s,genvar num_ty) svs in
          let rec go tm =
            match tm with
              Comb(Comb(Const("termval",_),w'),s)
                when w' = w && can (assoc s) zs -> assoc s zs
            | Comb(f,x) -> mk_comb(go f,go x)
            | Abs(bv,bod) -> mk_abs(bv,go bod)
            | _ -> tm in
          let pat = go r in
          if vfree_in w pat || exists (fun s -> vfree_in s pat) svs then
            failwith ("SIGMA1V_RULE: bad termval theorem: "^string_of_thm th)
          else
          let params = subtract ivs (w::svs) in
          let lcs = subtract (frees pat) (map snd zs @ params) in
          atoms,exacts,(th1,w,zs,lcs,pat)::terms,unfs
        else atoms,exacts,terms,th::unfs
      else failwith ("SIGMA1V_RULE: unexpected theorem: "^string_of_thm th) in
    let addl th acc = try add th acc with Failure _ -> acc in
    let atoms,exacts,terms,unfs =
      itlist add ths (itlist addl aths ([],[],[],[])) in
    atoms,exacts,terms,unfs,ref [] in
  let num_eq_false k x = EQF_ELIM(NUM_EQ_CONV(mk_eq(k,x))) in
  (* ((x |-> a) v) k to a or v k, for the fixed valuation v. *)
  let vm1 tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("|->",_),x),a),w),k) when w = vv ->
        if dest_small_numeral k = dest_small_numeral x
        then SPECL [w;x;a] vm_same_n
        else MP (SPECL [w;x;a;k] vm_other_n) (num_eq_false k x)
    | _ -> failwith "vm1" in
  let vm_body = ONCE_DEPTH_CONV vm1 in
  (* Evaluate ((k1 |-> t1) ... ar_V) k. *)
  let rec vm_eval_t tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("|->",_),x),a),w),k) ->
        if dest_small_numeral k = dest_small_numeral x
        then SPECL [w;x;a] vm_same_t
        else let th1 = MP (SPECL [w;x;a;k] vm_other_t) (num_eq_false k x) in
             TRANS th1 (vm_eval_t(rand(concl th1)))
    | _ -> REFL tm in
  let exact_conv ths tm =
    try find (fun th -> lhs(concl th) = tm) ths
    with Failure _ -> failwith "exact_conv" in
  let rec list_beta tm =
    match tm with
      Comb(_,_) ->
        let th = RATOR_CONV list_beta tm in
        let tm' = rand(concl th) in
        if is_redex tm' then TRANS th (BETA_CONV tm') else th
    | _ -> REFL tm in
  let rec fvt_simple t =
    match t with
      Const("ar_Z",_) -> true
    | Comb(Const("ar_V",_),k) -> is_numeral k
    | Comb(Const("Suc",_),t1) -> fvt_simple t1
    | Comb(Const("numeral",_),_) -> true
    | Comb(Comb(Const(c,_),t1),t2) ->
        (c = "++++" || c = "***" || c = "arith_pair") &&
        fvt_simple t1 && fvt_simple t2
    | _ -> false in
  let fvt_conv = REWRITE_CONV[FVT; FVT_PAIR; FVT_NUMERAL; IN_UNION;
                              IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] in
  let fvt_prove x t = EQT_ELIM(fvt_conv(vsubst [x,x_var; t,t_var] fvt_tm)) in
  (* !b1..bk. h /\ q ==> p  to  h ==> !b1..bk. q ==> p (h free of the bi). *)
  let rec pull_out tm =
    if is_forall tm then
      (BINDER_CONV pull_out THENC REWR_CONV RIGHT_FORALL_IMP_THM) tm
    else if is_neg tm && is_exists(rand tm) then
      (REWR_CONV NOT_EXISTS_THM THENC pull_out) tm
    else if is_neg tm && is_conj(rand tm) then REWR_CONV nand_imp tm
    else if is_imp tm && is_conj(lhand tm) then REWR_CONV IMP_CONJ tm
    else if is_imp tm then REFL tm
    else failwith "pull_out" in
  let combine lem th1 th2 =
    let th = MP (INST [rand(concl th1),r_var; rand(concl th2),s2_var] lem)
                (CONJ th1 th2) in
    CONV_RULE (RAND_CONV(ABS_CONV(BINOP_CONV BETA_CONV))) th in
  let unfold unfs tm =
    try Some(tryfind (fun th -> REWR_CONV th tm) unfs)
    with Failure _ -> None in
  let sig_eq eq = AP_TERM sigma1v_tm (ABS vv eq) in
  (* Reification of num expressions: t and |- termval v t = e. A closed    *)
  (* e gives numeral e (or ar_Z); reify_opt returns None for closed e.         *)
  let closed e = if e = zero_tm then z_tm,saa_sigma1v_rule_TV_Z
                 else mk_comb(numeral_tm,e),SPEC e saa_sigma1v_rule_TV_NUM in
  let rec reify ctx e =
    match reify_opt ctx e with Some r -> r | None -> closed e
  and reify_opt ctx e =
    match e with
      Comb(f,k) when f = vv -> Some(mk_comb(vcon_tm,k),SPEC k
                                    saa_sigma1v_rule_TV_V)
    | Comb(Const("SUC",_),e1) ->
        (match reify_opt ctx e1 with
           None -> None
         | Some(t1,th1) ->
             Some(mk_comb(suc_otm,t1),
                  TRANS (SPEC t1 saa_sigma1v_rule_TV_SUC) (AP_TERM suc_tm th1)))
    | Comb(Comb(Const("+",_),e1),e2) -> binop ctx oadd_tm saa_sigma1v_rule_TV_ADD
      add_tm e1 e2
    | Comb(Comb(Const("*",_),e1),e2) -> binop ctx omul_tm saa_sigma1v_rule_TV_MUL
      mul_tm e1 e2
    | Comb(Comb(Const("NPAIR",_),e1),e2) ->
        binop ctx pair_otm saa_sigma1v_rule_TV_PAIR npair_tm e1 e2
    | _ -> if vfree_in vv e then Some(reify_gen ctx e) else None
  and reify_gen ctx e =
    let _,_,terms,unfs,_ = ctx in
    match e with
      Comb(Abs(_,_),_) ->
        let eq = BETA_CONV e in
        let t,th = try reify ctx (rand(concl eq))
                   with Saa_unreif _ -> raise(Saa_unreif e) in
        t,TRANS th (SYM eq)
    | _ ->
        try tryfind (fun te -> try_term ctx te e) terms with Failure _ ->
        match unfold unfs e with
          Some eq -> let t,th = try reify ctx (rand(concl eq))
                                with Saa_unreif _ -> raise(Saa_unreif e) in
                     t,TRANS th (SYM eq)
        | None -> raise(Saa_unreif e)
  and binop ctx otm tvth op e1 e2 =
    match reify_opt ctx e1,reify_opt ctx e2 with
      None,None -> None
    | r1,r2 ->
        let t1,th1 = match r1 with Some r -> r | None -> closed e1 in
        let t2,th2 = match r2 with Some r -> r | None -> closed e2 in
        Some(mk_comb(mk_comb(otm,t1),t2),
             TRANS (SPECL [t1;t2] tvth) (MK_COMB(AP_TERM op th1,th2)))
  and try_term ctx (th,w,zs,lcs,pat) e =
    let bcs,tmin,tyin = term_match lcs pat e in
    let zvs = map snd zs in
    if tyin <> [] ||
       exists (fun (t,x) -> not(mem x zvs) && vfree_in vv t) tmin
    then failwith "try_term" else
    let rs = map (fun (s,z) -> s,reify ctx (rev_assoc z tmin)) zs in
    let tmin' = (vv,w)::(map (fun (s,(t,_)) -> t,s) rs @
                         filter (fun (_,x) -> not(mem x zvs)) tmin) in
    let th1 = INSTANTIATE (bcs,tmin',[]) th in
    let th2 = CONV_RULE (RAND_CONV(ONCE_DEPTH_CONV
                (exact_conv (map (snd o snd) rs)))) th1 in
    rand(lhs(concl th2)),th2 in
  (* The prover: |- sigma1v (\v. p), with fresh indices from n on. *)
  let rec prove_fm ctx n p =
    if not(vfree_in vv p) then SPEC p const_th
    else if is_conj p then
      let l,r = dest_conj p in
      combine and_th (prove_fm ctx n l) (prove_fm ctx n r)
    else if is_disj p then
      let l,r = dest_disj p in
      combine or_th (prove_fm ctx n l) (prove_fm ctx n r)
    else if is_exists p then
      let a,q = dest_exists p in
      if type_of a = bool_ty then via ctx n (REWR_CONV EXISTS_BOOL_THM) p
      else if type_of a = num_ty then pexists ctx n a q
      else saa_fail "quantifier over a type other than num or bool" p
    else if is_forall p then
      let a,q = dest_forall p in
      if type_of a = bool_ty then via ctx n (REWR_CONV FORALL_BOOL_THM) p
      else if type_of a = num_ty then pforall ctx n p a q
      else saa_fail "quantifier over a type other than num or bool" p
    else if is_neg p then pneg ctx n p
    else if is_imp p then via ctx n (REWR_CONV imp_disj) p
    else if is_iff p then via ctx n (REWR_CONV iff_disj) p
    else if is_cond p then via ctx n (REWR_CONV cond_disj) p
    else patom ctx n p
  and via ctx n conv p = via_eq ctx n (conv p)
  and via_eq ctx n eq =
    let th = prove_fm ctx n (rand(concl eq)) in
    EQ_MP (SYM(sig_eq eq)) th
  and pexists ctx n a q =
    let x = mk_small_numeral n in
    let thq = prove_fm ctx (n + 1) (vsubst [mk_comb(vv,x),a] q) in
    let th = MP (INST [rand(concl thq),r_var; x,x_var] ex_th) thq in
    CONV_RULE (RAND_CONV(ABS_CONV(BINDER_CONV(BETA_CONV THENC vm_body)))) th
  and pforall ctx n p a q =
    if is_imp q then
      let h,bod = dest_imp q in
      if is_conj h then via ctx n (BINDER_CONV(REWR_CONV IMP_CONJ)) p
      else if is_numop "<=" h && lhand h = a && not(vfree_in a (rand h))
      then via ctx n (BINDER_CONV(LAND_CONV(REWR_CONV le_suc))) p
      else if is_numop "<" h && lhand h = a && not(vfree_in a (rand h))
      then pball ctx n p a (rand h) bod
      else saa_fail "unbounded universal quantifier" p
    else if is_neg q && is_conj(rand q) then
      via ctx n (BINDER_CONV(REWR_CONV nand_imp)) p
    else if is_forall q || (is_neg q && is_exists(rand q)) then
      let eq = try BINDER_CONV pull_out p
               with Failure _ -> saa_fail "unbounded universal quantifier" p in
      via_eq ctx n eq
    else saa_fail "unbounded universal quantifier" p
  and pball ctx n p a e bod =
    let reified =
      try let t,tht = reify ctx e in
          if fvt_simple t then Some(t,tht) else None
      with Saa_unreif _ -> None in
    match reified with
      None -> via ctx n (REWR_CONV SAA_BALL_LIFT) p
    | Some(t,tht) ->
        let x = mk_small_numeral n in
        let fv = fvt_prove x t in
        let thq = prove_fm ctx (n + 1) (vsubst [mk_comb(vv,x),a] bod) in
        let th = MP (INST [rand(concl thq),r_var; x,x_var; t,t_var] ball_th)
                    (CONJ thq fv) in
        CONV_RULE (RAND_CONV(ABS_CONV(BINDER_CONV
          (COMB2_CONV (RAND_CONV(RAND_CONV(exact_conv [tht])))
                      (BETA_CONV THENC vm_body))))) th
  and pneg ctx n p =
    let a = rand p in
    let viac conv = via ctx n conv p in
    if is_neg a then viac (REWR_CONV not_not)
    else if is_conj a then viac (REWR_CONV not_and)
    else if is_disj a then viac (REWR_CONV not_or)
    else if is_imp a then viac (REWR_CONV not_imp)
    else if is_iff a then viac (REWR_CONV not_iff)
    else if is_cond a then viac (REWR_CONV not_cond)
    else if is_exists a then viac (REWR_CONV NOT_EXISTS_THM)
    else if is_forall a then viac (REWR_CONV NOT_FORALL_THM)
    else if is_numop "=" a then viac (REWR_CONV not_eq)
    else if is_numop "<" a then viac (REWR_CONV NOT_LT)
    else if is_numop "<=" a then viac (REWR_CONV NOT_LE)
    else if is_numop ">" a then viac (RAND_CONV(REWR_CONV GT))
    else if is_numop ">=" a then viac (RAND_CONV(REWR_CONV GE))
    else if is_eq a && is_pair(lhs a) && is_pair(rhs a) then
      viac (RAND_CONV(REWR_CONV PAIR_EQ))
    else if can (find_term is_redex) a then
      viac (RAND_CONV(TOP_DEPTH_CONV BETA_CONV))
    else let _,_,_,unfs,_ = ctx in
         match unfold unfs a with
           Some eq -> viac (RAND_CONV(K eq))
         | None -> saa_fail "cannot negate (not Delta-0)" a
  and patom ctx n a =
    let atoms,_,_,unfs,_ = ctx in
    let cands = ref [] in
    let try1 entry =
      try try_atom ctx entry a
      with Saa_unreif u -> (cands := u::(!cands); failwith "try1") in
    try tryfind try1 atoms with Failure _ ->
    let liftc u = match !cands with c::_ -> lift ctx n c a
                                  | [] -> lift ctx n u a in
    if is_rtc a then
      try prtc ctx n a with Saa_unreif u -> liftc u
    else if can (find_term is_redex) a then
      via ctx n (TOP_DEPTH_CONV BETA_CONV) a
    else match unfold unfs a with
      Some eq -> via_eq ctx n eq
    | None ->
    if is_numop ">" a then via ctx n (REWR_CONV GT) a
    else if is_numop ">=" a then via ctx n (REWR_CONV GE) a
    else if is_eq a && is_pair(lhs a) && is_pair(rhs a) then
      via ctx n (REWR_CONV PAIR_EQ) a
    else if is_numop "=" a || is_numop "<" a || is_numop "<=" a then
      try parith ctx a with Saa_unreif u -> liftc u
    else match !cands with
      u::_ -> lift ctx n u a
    | [] -> saa_fail "unsupported atom" a
  and try_atom ctx (th,pat,kz,lcs) a =
    let bcs,tmin,tyin as inst = term_match lcs pat a in
    let zvs = map snd kz in
    if (tyin <> [] && hyp th <> []) ||
       exists (fun (t,x) -> not(mem x zvs) && vfree_in vv t) tmin
    then failwith "try_atom" else
    let th1 = INSTANTIATE inst th in
    let th2 = apply_atom ctx th1 (map (fun (k,z) -> k,rev_assoc z tmin) kz) in
    if aconv (body(rand(concl th2))) a then th2 else failwith "try_atom"
  and apply_atom ctx th kes =
    if forall (fun (k,e) -> e = mk_comb(vv,mk_small_numeral k)) kes then th
    else
    let rths = map (fun (k,e) -> let t,tht = reify ctx e in k,t,tht) kes in
    let s = itlist (fun (k,t,_) acc ->
                      list_mk_comb(valmod_t,[mk_small_numeral k;t;acc]))
                   rths vcon_tm in
    let th1 = MP (INST [rand(concl th),r_var; s,sf_var] subst_th) th in
    let lam_s = rand(body(rand(concl th1))) in
    let conv1 tm =
      match tm with
        Comb(f,k0) when f = lam_s ->
          let kk = dest_small_numeral k0 in
          let _,_,tht = find (fun (k,_,_) -> k = kk) rths in
          let th2 = BETA_CONV tm in
          let th3 = AP_TERM termval_v (vm_eval_t(rand(rand(concl th2)))) in
          TRANS (TRANS th2 th3) tht
      | _ -> failwith "conv1" in
    CONV_RULE (RAND_CONV(ABS_CONV(BETA_CONV THENC ONCE_DEPTH_CONV conv1))) th1
  and graph_exists ctx u =
    let atoms,_,_,_,_ = ctx in
    let tm = mk_eq(genvar num_ty,u) in
    exists (fun (th,pat,kz,lcs) ->
      can (fun () ->
        let _,tmin,tyin = term_match lcs pat tm in
        let zvs = map snd kz in
        if tyin <> [] ||
           exists (fun (t,x) -> not(mem x zvs) && vfree_in vv t) tmin
        then failwith "graph_exists" else ()) ()) atoms
  and lift ctx n u a =
    let _,_,_,unfs,_ = ctx in
    if not(free_in u a) then saa_fail "unsupported subterm" u else
    if is_redex u then via_eq ctx n (SUBS_CONV [BETA_CONV u] a) else
    match unfold unfs u with
      Some eq -> via_eq ctx n (SUBS_CONV [eq] a)
    | None ->
    let lem,args =
      if is_numop "-" u then SAA_LIFT_SUB,[lhand u; rand u]
      else if is_numop "DIV" u then SAA_LIFT_DIV,[lhand u; rand u]
      else if is_numop "MOD" u then SAA_LIFT_MOD,[lhand u; rand u]
      else if is_cond u then
        let b,(e1,e2) = dest_cond u in SAA_LIFT_COND,[b; e1; e2]
      else if not(is_eq a && rhs a = u && is_comb(lhs a) &&
                  rator(lhs a) = vv) && graph_exists ctx u
      then SAA_LIFT_EQ,[u]
      else saa_fail "unsupported subterm" u in
    let y = variant (frees a) y_var in
    let th = SPECL (mk_abs(y,subst [y,u] a)::args) lem in
    let eq = CONV_RULE (LAND_CONV BETA_CONV THENC
                        RAND_CONV(BINDER_CONV(RAND_CONV BETA_CONV))) th in
    via_eq ctx n eq
  and parith ctx a =
    let op = rator(rator a) in
    let t1,th1 = reify ctx (lhand a) in
    let t2,th2 = reify ctx (rand a) in
    let lem = match fst(dest_const op) with
                "=" -> teq_th | "<" -> tlt_th | _ -> tle_th in
    EQ_MP (sig_eq(MK_COMB(AP_TERM op th1,th2))) (INST [t1,s_var; t2,t_var] lem)
  and prel ctx r k =
    let _,_,_,_,cache = ctx in
    try assoc (r,k) (!cache) with Failure _ ->
    let app = list_mk_comb(r,map (fun i -> mk_comb(vv,mk_small_numeral i))
                                 (0--(k-1))) in
    let th = if is_abs(fst(strip_comb app)) then via ctx k list_beta app
             else prove_fm ctx k app in
    (cache := ((r,k),th)::(!cache); th)
  and prtc ctx n a =
    match strip_comb a with
      rtc,[r;e1;e2] ->
        if not(vfree_in vv r) then
          let thr = prel ctx r 2 in
          let t1,th1 = reify ctx e1 in
          let t2,th2 = reify ctx e2 in
          let th = MP (INST [r,rr_var; t1,s_var; t2,t_var] rtc_th) thr in
          EQ_MP (sig_eq(MK_COMB(AP_TERM (mk_comb(rtc,r)) th1,th2))) th
        else if is_comb r && not(vfree_in vv (rator r)) &&
                type_of(rand r) = num_ty then
          let r0 = rator r and e0 = rand r in
          let thr = prel ctx r0 3 in
          let t0,th0 = reify ctx e0 in
          let t1,th1 = reify ctx e1 in
          let t2,th2 = reify ctx e2 in
          let th = MP (INST [r0,rr3_var; t0,p_var; t1,s_var; t2,t_var]
                            rtcp_th) thr in
          EQ_MP (sig_eq(MK_COMB(MK_COMB(AP_TERM rtc (AP_TERM r0 th0),th1),
                                th2))) th
        else
          (match vindices r with
             [k] ->
               let vk = mk_comb(vv,mk_small_numeral k) in
               let q = variant (frees r) q_var in
               let beq = BETA_CONV(mk_comb(mk_abs(q,subst [q,vk] r),vk)) in
               via_eq ctx n (AP_THM (AP_THM (AP_TERM rtc (SYM beq)) e1) e2)
           | ks ->
               let vks = map (fun k -> mk_comb(vv,mk_small_numeral k)) ks in
               let avoid = frees r in
               let qs = itlist (fun i l -> variant (l @ avoid)
                          (mk_var("q"^string_of_int i,num_ty))::l)
                          (1--length ks) [] in
               let q = variant (qs @ avoid) q_var in
               let x = variant (q::qs @ avoid) x_var in
               let y = variant (x::q::qs @ avoid) y_var in
               let tup = end_itlist (mk_binop npair_tm) in
               let r0 = list_mk_abs([q;x;y],
                          list_mk_exists(qs,mk_conj(mk_eq(q,tup qs),
                            list_mk_comb(subst (zip qs vks) r,[x;y])))) in
               let feq = prove(mk_eq(r,mk_comb(r0,tup vks)),
                 REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
                 REWRITE_TAC[NPAIR_INJ; GSYM CONJ_ASSOC;
                             RIGHT_EXISTS_AND_THM; UNWIND_THM1]) in
               via_eq ctx n (AP_THM (AP_THM (AP_TERM rtc feq) e1) e2))
    | _ -> saa_fail "RTC" a in
  fun ths aths tm ->
    let lam = if is_comb tm && rator tm = sigma1v_tm then rand tm else tm in
    if type_of lam <> pred_ty then saa_fail "expected sigma1v (\\v. P)" tm
    else
    let goal = mk_comb(sigma1v_tm,lam) in
    try find (fun th -> aconv (concl th) goal) (ths @ aths) with Failure _ ->
    let w,_ = try dest_abs lam
              with Failure _ -> saa_fail "expected sigma1v (\\v. P)" tm in
    if type_of w <> type_of vv then saa_fail "expected sigma1v (\\v. P)" tm
    else
    let lam' = if w = vv then lam
               else if vfree_in vv lam
               then saa_fail "rename the free variable v" tm
               else mk_abs(vv,vsubst [vv,w] (body lam)) in
    let p = body lam' in
    let ctx = classify (ths @ !saa_default_atoms @ !saa_default_terms @
                        !saa_default_unfolds) aths in
    let th = prove_fm ctx (vscan p + 1) p in
    EQ_MP (ALPHA (concl th) goal) th;;

let SIGMA1V_RULE ths tm = saa_sigma1v_rule ths [] tm;;

let SIGMA1V_TAC ths =
  let ok th =
    let c = snd(strip_forall(concl th)) in
    (is_comb c && is_const(rator c) && fst(dest_const(rator c)) = "sigma1v") ||
    (is_eq c && is_comb(lhs c) && is_comb(rator(lhs c)) &&
     is_const(rator(rator(lhs c))) &&
     fst(dest_const(rator(rator(lhs c)))) = "termval") in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  (fun (asl,w as g) ->
     ACCEPT_TAC (saa_sigma1v_rule ths (filter ok (map snd asl)) w) g);;

(* ------------------------------------------------------------------------- *)
(* Parametrized primitive recursion: RTC on states NPAIR p (NPAIR n y).      *)
(* ------------------------------------------------------------------------- *)

let SAA_PRIMRECP_RTC = prove
 (`!e g p n y.
      RTC (\a b. ?p n r. a = NPAIR p (NPAIR n r) /\
                         b = NPAIR p (NPAIR (SUC n) (g p n r)))
          (NPAIR p (NPAIR 0 (e p))) (NPAIR p (NPAIR n y)) <=>
      primrecp e g p n = y`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ONCE_REWRITE_TAC[RTC_CASES_L] THEN
  REWRITE_TAC[NPAIR_INJ; NOT_SUC; GSYM NOT_SUC; SUC_INJ; primrecp] THEN
  ASM_MESON_TAC[]);;

let SIGMA1V_PRIMREC = prove
 (`!e g. sigma1v (\v. v 1 = e (v 0)) /\
        sigma1v (\v. v 3 = g (v 0) (v 1) (v 2))
        ==> sigma1v (\v. v 2 = primrecp e g (v 0) (v 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p n y. y = primrecp e g p n <=>
            ?c. c = e p /\
                RTC (\a b. ?p n r. a = NPAIR p (NPAIR n r) /\
                                   b = NPAIR p (NPAIR (SUC n) (g p n r)))
                    (NPAIR p (NPAIR 0 c)) (NPAIR p (NPAIR n y))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[UNWIND_THM2; SAA_PRIMRECP_RTC] THEN MESON_TAC[];
    SIGMA1V_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The graph of EXP, a default atom of SIGMA1V_RULE and SIGMA1V_TAC.         *)
(* ------------------------------------------------------------------------- *)

let SAA_EXP_PRIMRECP = prove
 (`!p n. p EXP n = primrecp (\p. 1) (\p n y. y * p) p n`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[primrecp; EXP; MULT_AC]);;

let SAA_EXP_GRAPH = prove
 (`sigma1v (\v. v 2 = v 0 EXP v 1)`,
  REWRITE_TAC[SAA_EXP_PRIMRECP] THEN MATCH_MP_TAC SIGMA1V_PRIMREC THEN
  CONJ_TAC THEN SIGMA1V_TAC[]);;

saa_default_atoms := [SAA_EXP_GRAPH];;

(* ------------------------------------------------------------------------- *)
(* Generic facts about RTC on stacks.                                        *)
(* ------------------------------------------------------------------------- *)

let SAB_RTC_SNOC = prove
 (`!R a b:A. RTC R a b ==> !c. R b c ==> RTC R a c`,
  MESON_TAC[RTC_TRANS; RTC_INC]);;

let SAB_RTC_PUSH = prove
 (`!R p. (!l. RTC R l (NPAIR p l))
         ==> !a b. RTC R a b ==> RTC R a (NPAIR p b)`,
  MESON_TAC[RTC_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Codes: the image of each constructor under zcode o h10_tvp, the symbol    *)
(* codes as finite disjunctions, and the integer codes.                      *)
(* ------------------------------------------------------------------------- *)

let SAB_ZICODE_NEG1 = prove
 (`zicode(--(&1)) = 1`,
  REWRITE_TAC[zicode] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV);;

let SAB_ZICODE_SURJ = prove
 (`!n. ?c. zicode c = n`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `n:num` EVEN_OR_ODD) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
                REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS]) THENL
   [EXISTS_TAC `&k:int` THEN REWRITE_TAC[SZR_ZICODE_NUM];
    EXISTS_TAC `--(&(SUC k)):int` THEN
    REWRITE_TAC[zicode; INT_NEG_NEG; NUM_OF_INT_OF_NUM;
                INT_ARITH `!k. &0 <= --(&(SUC k)):int <=> F`] THEN
    ARITH_TAC]);;

let SAB_TVP_ZCODE = prove
 (`(!j. zcode(h10_tvp (HConst j)) = NPAIR 0 (NPAIR 0 (NPAIR 0 j))) /\
   (zcode(h10_tvp HZero) = NPAIR 1 0) /\
   (zcode(h10_tvp HOne) = NPAIR 1 2) /\
   (!t u. zcode(h10_tvp (HAdd t u)) =
          NPAIR 2 (NPAIR (zcode(h10_tvp t)) (zcode(h10_tvp u)))) /\
   (!t. zcode(h10_tvp (HNeg t)) =
        NPAIR 3 (NPAIR (NPAIR 1 1) (zcode(h10_tvp t)))) /\
   (!t u. zcode(h10_tvp (HMul t u)) =
          NPAIR 3 (NPAIR (zcode(h10_tvp t)) (zcode(h10_tvp u)))) /\
   (!j t. zcode(h10_tvp (HCoord j t)) =
          NPAIR 0 (NPAIR 0 (h10_gtcode (HCoord j t)))) /\
   (!K z t. zcode(h10_tvp (HSk1 K z t)) =
            NPAIR 0 (NPAIR 0 (h10_gtcode (HSk1 K z t)))) /\
   (!K z t u. zcode(h10_tvp (HSk2 K z t u)) =
              NPAIR 0 (NPAIR 0 (h10_gtcode (HSk2 K z t u))))`,
  REWRITE_TAC[h10_tvp; zcode; h10_avar; zneg; SZR_ZICODE_NUM;
              SAB_ZICODE_NEG1; h10_gtcode; ARITH]);;

let SAB_ZREN_ZCODE = prove
 (`(!j. zcode(h10_zren (ZVar j)) = NPAIR 0 (NPAIR 0 (NPAIR 0 j))) /\
   (!c. zcode(h10_zren (ZConst c)) = NPAIR 1 (zicode c)) /\
   (!s t. zcode(h10_zren (ZAdd s t)) =
          NPAIR 2 (NPAIR (zcode(h10_zren s)) (zcode(h10_zren t)))) /\
   (!s t. zcode(h10_zren (ZMul s t)) =
          NPAIR 3 (NPAIR (zcode(h10_zren s)) (zcode(h10_zren t))))`,
  REWRITE_TAC[h10_zren; zcode; h10_avar; h10_gtcode]);;

let SAB_S1CODE_ARITH = prove
 (`!s. (?z. s = h10_s1code z) <=>
       ?n. s = NPAIR 0 n \/ s = NPAIR 1 0 \/ s = NPAIR 2 n \/
           s = NPAIR 3 n \/ s = NPAIR 4 n \/
           s = NPAIR 5 (NPAIR n 0) \/ s = NPAIR 5 (NPAIR n 1) \/
           s = NPAIR 6 (NPAIR n 0) \/ s = NPAIR 6 (NPAIR n 1)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:h10sym1` SUBST1_TAC) THEN
    MP_TAC(SPEC `z:h10sym1` (cases "h10sym1")) THEN
    REWRITE_TAC[LEFT_OR_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[h10_s1code] THEN
    TRY(BOOL_CASES_TAC `a1:bool`) THEN REWRITE_TAC[NPAIR_INJ; ARITH_EQ] THEN
    MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST(map (fun z -> EXISTS_TAC z THEN REWRITE_TAC[h10_s1code] THEN NO_TAC)
      [`SyU n`; `SyV`; `SyR n`; `SyB n`; `SyW n`; `SyH n F`; `SyH n T`;
       `SyJ n F`; `SyJ n T`])]);;

let SAB_S2CODE_ARITH = prove
 (`!s. (?z. s = h10_s2code z) <=>
       ?nu k w. s = NPAIR nu (NPAIR 0 (NPAIR k w)) \/
                s = NPAIR nu (NPAIR 1 (NPAIR k w))`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:h10sym2` SUBST1_TAC) THEN
    MP_TAC(SPEC `z:h10sym2` (cases "h10sym2")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[h10_s2code] THEN
    BOOL_CASES_TAC `a1:bool` THEN REWRITE_TAC[NPAIR_INJ] THEN MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST(map (fun z -> EXISTS_TAC z THEN REWRITE_TAC[h10_s2code] THEN NO_TAC)
      [`SyX nu F k w`; `SyX nu T k w`])]);;

(* ------------------------------------------------------------------------- *)
(* The machine for h10_tvp: one disjunct per constructor of h10gt. Atomic    *)
(* terms t (HConst, HCoord, HSk1, HSk2) have the value ZVar(h10_avar t),     *)
(* with code NPAIR 0 (NPAIR 0 (h10_gtcode t)).                               *)
(* ------------------------------------------------------------------------- *)

let sab_tvp1 = new_definition
 `sab_tvp1 x y <=>
    (?j l. x = l /\
           y = NPAIR (NPAIR (NPAIR 0 j) (NPAIR 0 (NPAIR 0 (NPAIR 0 j)))) l) \/
    (?l. x = l /\ y = NPAIR (NPAIR (NPAIR 1 0) (NPAIR 1 0)) l) \/
    (?l. x = l /\ y = NPAIR (NPAIR (NPAIR 2 0) (NPAIR 1 2)) l) \/
    (?a b c d l. x = NPAIR (NPAIR a b) (NPAIR (NPAIR c d) l) /\
                 y = NPAIR (NPAIR (NPAIR 3 (NPAIR a c))
                                  (NPAIR 2 (NPAIR b d))) l) \/
    (?a b l. x = NPAIR (NPAIR a b) l /\
             y = NPAIR (NPAIR (NPAIR 4 a)
                              (NPAIR 3 (NPAIR (NPAIR 1 1) b))) l) \/
    (?a b c d l. x = NPAIR (NPAIR a b) (NPAIR (NPAIR c d) l) /\
                 y = NPAIR (NPAIR (NPAIR 5 (NPAIR a c))
                                  (NPAIR 3 (NPAIR b d))) l) \/
    (?j a b l g. g = NPAIR 6 (NPAIR j a) /\
                 x = NPAIR (NPAIR a b) l /\
                 y = NPAIR (NPAIR g (NPAIR 0 (NPAIR 0 g))) l) \/
    (?K s a b l g. (?z. s = h10_s1code z) /\
                   g = NPAIR 7 (NPAIR K (NPAIR s a)) /\
                   x = NPAIR (NPAIR a b) l /\
                   y = NPAIR (NPAIR g (NPAIR 0 (NPAIR 0 g))) l) \/
    (?K s a b c d l g. (?z. s = h10_s2code z) /\
                       g = NPAIR 8 (NPAIR K (NPAIR s (NPAIR a c))) /\
                       x = NPAIR (NPAIR a b) (NPAIR (NPAIR c d) l) /\
                       y = NPAIR (NPAIR g (NPAIR 0 (NPAIR 0 g))) l)`;;

let SAB_TVP1_SIGMA1V = prove
 (`sigma1v (\v. sab_tvp1 (v 0) (v 1))`,
  REWRITE_TAC[sab_tvp1; SAB_S1CODE_ARITH; SAB_S2CODE_ARITH] THEN
  SIGMA1V_TAC[]);;

let SAB_TVP1_ALLN = prove
 (`!x y. sab_tvp1 x y
         ==> ALLN (\p. ?t. p = NPAIR (h10_gtcode t) (zcode(h10_tvp t))) x
         ==> ALLN (\p. ?t. p = NPAIR (h10_gtcode t) (zcode(h10_tvp t))) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sab_tvp1] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ALLN; NPAIR_INJ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST(map (fun w -> EXISTS_TAC w THEN
                      REWRITE_TAC[h10_gtcode; SAB_TVP_ZCODE] THEN NO_TAC)
    [`HConst j`; `HZero`; `HOne`; `HAdd t t'`; `HNeg t`; `HMul t t'`;
     `HCoord j t`; `HSk1 K z t`; `HSk2 K z t t'`]));;

let SAB_TVP1_STEPS = prove
 (`(!st l j. RTC sab_tvp1 st l
             ==> RTC sab_tvp1 st
                   (NPAIR (NPAIR (h10_gtcode (HConst j))
                                 (zcode(h10_tvp (HConst j)))) l)) /\
   (!st l. RTC sab_tvp1 st l
           ==> RTC sab_tvp1 st
                 (NPAIR (NPAIR (h10_gtcode HZero)
                               (zcode(h10_tvp HZero))) l)) /\
   (!st l. RTC sab_tvp1 st l
           ==> RTC sab_tvp1 st
                 (NPAIR (NPAIR (h10_gtcode HOne)
                               (zcode(h10_tvp HOne))) l)) /\
   (!st l t u.
       RTC sab_tvp1 st
         (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t)))
                (NPAIR (NPAIR (h10_gtcode u) (zcode(h10_tvp u))) l))
       ==> RTC sab_tvp1 st
             (NPAIR (NPAIR (h10_gtcode (HAdd t u))
                           (zcode(h10_tvp (HAdd t u)))) l)) /\
   (!st l t.
       RTC sab_tvp1 st (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t))) l)
       ==> RTC sab_tvp1 st
             (NPAIR (NPAIR (h10_gtcode (HNeg t))
                           (zcode(h10_tvp (HNeg t)))) l)) /\
   (!st l t u.
       RTC sab_tvp1 st
         (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t)))
                (NPAIR (NPAIR (h10_gtcode u) (zcode(h10_tvp u))) l))
       ==> RTC sab_tvp1 st
             (NPAIR (NPAIR (h10_gtcode (HMul t u))
                           (zcode(h10_tvp (HMul t u)))) l)) /\
   (!st l j t.
       RTC sab_tvp1 st (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t))) l)
       ==> RTC sab_tvp1 st
             (NPAIR (NPAIR (h10_gtcode (HCoord j t))
                           (zcode(h10_tvp (HCoord j t)))) l)) /\
   (!st l K z t.
       RTC sab_tvp1 st (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t))) l)
       ==> RTC sab_tvp1 st
             (NPAIR (NPAIR (h10_gtcode (HSk1 K z t))
                           (zcode(h10_tvp (HSk1 K z t)))) l)) /\
   (!st l K z t u.
       RTC sab_tvp1 st
         (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t)))
                (NPAIR (NPAIR (h10_gtcode u) (zcode(h10_tvp u))) l))
       ==> RTC sab_tvp1 st
             (NPAIR (NPAIR (h10_gtcode (HSk2 K z t u))
                           (zcode(h10_tvp (HSk2 K z t u)))) l))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP SAB_RTC_SNOC) THEN
  REWRITE_TAC[sab_tvp1; h10_gtcode; SAB_TVP_ZCODE] THEN MESON_TAC[]);;

let SAB_TVP1_RTC = prove
 (`!t st. RTC sab_tvp1 st
            (NPAIR (NPAIR (h10_gtcode t) (zcode(h10_tvp t))) st)`,
  MATCH_MP_TAC h10gt_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN REPEAT GEN_TAC THEN
  FIRST(map MATCH_MP_TAC (CONJUNCTS SAB_TVP1_STEPS)) THEN
  REPEAT(FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP SAB_RTC_PUSH)) THEN
  REWRITE_TAC[RTC_REFL]);;

let SAB_TVP_GRAPH = prove
 (`!c y. (?t. c = h10_gtcode t /\ y = zcode (h10_tvp t)) <=>
         RTC sab_tvp1 0 (NPAIR (NPAIR c y) 0)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[SAB_TVP1_RTC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. RTC sab_tvp1 x y
          ==> ALLN (\p. ?t. p = NPAIR (h10_gtcode t) (zcode(h10_tvp t))) x
          ==> ALLN (\p. ?t. p = NPAIR (h10_gtcode t) (zcode(h10_tvp t))) y`
   (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THENL
   [MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[SAB_TVP1_ALLN] THEN MESON_TAC[];
    REWRITE_TAC[ALLN; NPAIR_INJ]]);;

let H10_TVP_SIGMA1 = prove
 (`sigma1v (\v. ?t. v 0 = h10_gtcode t /\ v 1 = zcode (h10_tvp t))`,
  REWRITE_TAC[SAB_TVP_GRAPH] THEN SIGMA1V_TAC[SAB_TVP1_SIGMA1V]);;

(* ------------------------------------------------------------------------- *)
(* The machine for h10_zren: one disjunct per constructor of zterm.          *)
(* ------------------------------------------------------------------------- *)

let sab_zren1 = new_definition
 `sab_zren1 x y <=>
    (?j l. x = l /\
           y = NPAIR (NPAIR (NPAIR 0 j) (NPAIR 0 (NPAIR 0 (NPAIR 0 j)))) l) \/
    (?n l. x = l /\ y = NPAIR (NPAIR (NPAIR 1 n) (NPAIR 1 n)) l) \/
    (?a b c d l. x = NPAIR (NPAIR a b) (NPAIR (NPAIR c d) l) /\
                 y = NPAIR (NPAIR (NPAIR 2 (NPAIR a c))
                                  (NPAIR 2 (NPAIR b d))) l) \/
    (?a b c d l. x = NPAIR (NPAIR a b) (NPAIR (NPAIR c d) l) /\
                 y = NPAIR (NPAIR (NPAIR 3 (NPAIR a c))
                                  (NPAIR 3 (NPAIR b d))) l)`;;

let SAB_ZREN1_SIGMA1V = prove
 (`sigma1v (\v. sab_zren1 (v 0) (v 1))`,
  REWRITE_TAC[sab_zren1] THEN SIGMA1V_TAC[]);;

let SAB_ZREN1_ALLN = prove
 (`!x y. sab_zren1 x y
         ==> ALLN (\p. ?f. p = NPAIR (zcode f) (zcode(h10_zren f))) x
         ==> ALLN (\p. ?f. p = NPAIR (zcode f) (zcode(h10_zren f))) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sab_zren1] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ALLN; NPAIR_INJ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` SAB_ZICODE_SURJ) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
  FIRST(map (fun w -> EXISTS_TAC w THEN
                      ASM_REWRITE_TAC[zcode; SAB_ZREN_ZCODE] THEN NO_TAC)
    [`ZVar j`; `ZConst c`; `ZAdd f f'`; `ZMul f f'`]));;

let SAB_ZREN1_STEPS = prove
 (`(!st l j. RTC sab_zren1 st l
             ==> RTC sab_zren1 st
                   (NPAIR (NPAIR (zcode (ZVar j))
                                 (zcode(h10_zren (ZVar j)))) l)) /\
   (!st l c. RTC sab_zren1 st l
             ==> RTC sab_zren1 st
                   (NPAIR (NPAIR (zcode (ZConst c))
                                 (zcode(h10_zren (ZConst c)))) l)) /\
   (!st l s t.
       RTC sab_zren1 st
         (NPAIR (NPAIR (zcode s) (zcode(h10_zren s)))
                (NPAIR (NPAIR (zcode t) (zcode(h10_zren t))) l))
       ==> RTC sab_zren1 st
             (NPAIR (NPAIR (zcode (ZAdd s t))
                           (zcode(h10_zren (ZAdd s t)))) l)) /\
   (!st l s t.
       RTC sab_zren1 st
         (NPAIR (NPAIR (zcode s) (zcode(h10_zren s)))
                (NPAIR (NPAIR (zcode t) (zcode(h10_zren t))) l))
       ==> RTC sab_zren1 st
             (NPAIR (NPAIR (zcode (ZMul s t))
                           (zcode(h10_zren (ZMul s t)))) l))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP SAB_RTC_SNOC) THEN
  REWRITE_TAC[sab_zren1; zcode; SAB_ZREN_ZCODE] THEN SMT_TAC[]);;

let SAB_ZREN1_RTC = prove
 (`!f st. RTC sab_zren1 st
            (NPAIR (NPAIR (zcode f) (zcode(h10_zren f))) st)`,
  MATCH_MP_TAC zterm_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN REPEAT GEN_TAC THEN
  FIRST(map MATCH_MP_TAC (CONJUNCTS SAB_ZREN1_STEPS)) THEN
  REPEAT(FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP SAB_RTC_PUSH)) THEN
  REWRITE_TAC[RTC_REFL]);;

let SAB_ZREN_GRAPH = prove
 (`!c y. (?f. c = zcode f /\ y = zcode (h10_zren f)) <=>
         RTC sab_zren1 0 (NPAIR (NPAIR c y) 0)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[SAB_ZREN1_RTC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. RTC sab_zren1 x y
          ==> ALLN (\p. ?f. p = NPAIR (zcode f) (zcode(h10_zren f))) x
          ==> ALLN (\p. ?f. p = NPAIR (zcode f) (zcode(h10_zren f))) y`
   (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THENL
   [MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[SAB_ZREN1_ALLN] THEN MESON_TAC[];
    REWRITE_TAC[ALLN; NPAIR_INJ]]);;

let H10_ZREN_SIGMA1 = prove
 (`sigma1v (\v. ?f. v 0 = zcode f /\ v 1 = zcode (h10_zren f))`,
  REWRITE_TAC[SAB_ZREN_GRAPH] THEN SIGMA1V_TAC[SAB_ZREN1_SIGMA1V]);;

(* ------------------------------------------------------------------------- *)
(* The codes of the point constraints.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The code of zand as an opaque Sigma-1 function.                           *)
(* ------------------------------------------------------------------------- *)

let SAC_ZAND_CODE = prove
 (`?zc. (!p q. zcode (zand p q) = zc (zcode p) (zcode q)) /\
        sigma1v (\v. v 2 = zc (v 0) (v 1))`,
  EXISTS_TAC
   `\a b. NPAIR 2 (NPAIR (NPAIR 3 (NPAIR a a)) (NPAIR 3 (NPAIR b b)))` THEN
  REWRITE_TAC[zand; zcode] THEN SIGMA1V_TAC[]);;

(* Introduce zc, with the code equation labelled "zand" and the graph as an  *)
(* assumption for SIGMA1V_TAC; SAC_CODE_TAC unfolds codes with zand opaque.  *)

let SAC_ZAND_TAC =
  X_CHOOSE_THEN `zc:num->num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "zand") ASSUME_TAC) SAC_ZAND_CODE;;

let sac_code_defs =
  [zcode; zall; zany; zneg; zsub; znz; zfeq; zfnz; zfdiv; zfmul; zfadd;
   zfneg; zfsub; zfc; zfvar; zrv; zsb; h10_xvar; zgadd; zcurvept; zptd;
   zptv; h10_cvar; h10_avar; h10_gtcode; h10_tvp];;

let SAC_CODE_TAC ths =
  USE_THEN "zand" (fun th -> REWRITE_TAC(th :: ths @ sac_code_defs));;

(* ------------------------------------------------------------------------- *)
(* The code of h10_tvp t as an atom over the code of t.                      *)
(* ------------------------------------------------------------------------- *)

let SAC_TVP_LAM = prove
 (`sigma1v (\v. (\g P. ?t. g = h10_gtcode t /\ P = zcode (h10_tvp t))
                (v 0) (v 1))`,
  REWRITE_TAC[H10_TVP_SIGMA1]);;

let SAC_TVP_PULL = prove
 (`!R a. (?t. a = h10_gtcode t /\ R (h10_gtcode t) (zcode (h10_tvp t))) <=>
         (?P. (\g P. ?t. g = h10_gtcode t /\ P = zcode (h10_tvp t)) a P /\
              R a P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN MESON_TAC[]);;

(* ?t. a = h10_gtcode t /\ rest, where t occurs in rest only inside          *)
(* h10_gtcode t and zcode (h10_tvp t), to ?P. (\g P. ...) a P /\ rest'.      *)

let sac_pull_conv =
  let gt_tm = `h10_gtcode` and zc_tm = `zcode` and tvp_tm = `h10_tvp`
  and num_ty = `:num` in
  let beta2 = RATOR_CONV BETA_CONV THENC BETA_CONV in
  fun tm ->
    let t,bod = dest_exists tm in
    let eq1,rest = dest_conj bod in
    let a,gt = dest_eq eq1 in
    if gt <> mk_comb(gt_tm,t) then failwith "sac_pull_conv" else
    let ct = mk_comb(zc_tm,mk_comb(tvp_tm,t)) in
    let g = genvar num_ty and p = genvar num_ty in
    let rest' = subst [g,gt; p,ct] rest in
    if vfree_in t rest' then failwith "sac_pull_conv: other occurrences" else
    let th = ISPECL [mk_abs(g,mk_abs(p,rest')); a] SAC_TVP_PULL in
    let th1 = CONV_RULE
      (LAND_CONV(BINDER_CONV(RAND_CONV beta2)) THENC
       RAND_CONV(BINDER_CONV(RAND_CONV beta2))) th in
    TRANS (ALPHA tm (lhs(concl th1))) th1;;

(* ------------------------------------------------------------------------- *)
(* The code of m E(F) for a symbolic m (zmult).                              *)
(* ------------------------------------------------------------------------- *)

let SAC_ZMSTEPS_PRIMREC = prove
 (`!zc. (!p q. zcode (zand p q) = zc (zcode p) (zcode q))
        ==> !i n. zcode (zall (zmsteps (zsb (h10_xvar i) 1) n)) =
                  primrecp (\i. zcode (zall []))
                   (\i k y. zc (zcode (zgadd (zsb (zsb (h10_xvar i) 1) (SUC k))
                                         (zmpt (zsb (h10_xvar i) 1) 1)
                                         (zmpt (zsb (h10_xvar i) 1) (SUC k))
                                         (zmpt (zsb (h10_xvar i) 1)
                                               (SUC k + 1))))
                               y) i n`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[zmsteps; zall; primrecp]);;

let SAC_ZMSTEPS_SIGMA1 = prove
 (`sigma1v (\v. v 2 = zcode (zall (zmsteps (zsb (h10_xvar (v 0)) 1) (v 1))))`,
  SAC_ZAND_TAC THEN
  USE_THEN "zand" (fun th -> REWRITE_TAC[MATCH_MP SAC_ZMSTEPS_PRIMREC th]) THEN
  MATCH_MP_TAC SIGMA1V_PRIMREC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[zall; zcode] THEN SIGMA1V_TAC[];
    REWRITE_TAC[zmpt; ARITH_RULE `!k. ~(SUC k + 1 = 1)`; COND_RAND;
                COND_RATOR] THEN
    SAC_CODE_TAC[] THEN SIGMA1V_TAC[]]);;

let SAC_ZMULT_SIGMA1 = prove
 (`!m. sigma1v (\v. v 1 = zcode (zmult (zsb (h10_xvar (v 0)) 1) m
                                   (zfvar (zsb (h10_xvar (v 0)) 0) 0)
                                   (zfvar (zsb (h10_xvar (v 0)) 0) 1)))`,
  GEN_TAC THEN SAC_ZAND_TAC THEN
  SUBGOAL_THEN
   `?ms. (!i n. zcode (zall (zmsteps (zsb (h10_xvar i) 1) n)) = ms i n) /\
         sigma1v (\v. v 2 = ms (v 0) (v 1))`
   (X_CHOOSE_THEN `ms:num->num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "ms") ASSUME_TAC)) THENL
   [EXISTS_TAC `\i n. zcode (zall (zmsteps (zsb (h10_xvar i) 1) n))` THEN
    REWRITE_TAC[SAC_ZMSTEPS_SIGMA1];
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:num) = 0` THEN ASM_REWRITE_TAC[zmult] THENL
   [REWRITE_TAC[zcode] THEN SIGMA1V_TAC[]; ALL_TAC] THEN
  USE_THEN "zand" (fun th -> REWRITE_TAC[zall; zcode; th]) THEN
  USE_THEN "ms" (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(m:num) = 1` THEN ASM_REWRITE_TAC[zmpt] THEN
  SAC_CODE_TAC[] THEN SIGMA1V_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The point constraints.                                                    *)
(* ------------------------------------------------------------------------- *)

let H10_QPT_SIGMA1 = prove
 (`!m. sigma1v (\v. ?t. v 0 = h10_gtcode t /\
                       v 2 = zcode (h10_qpt m (h10_xvar (v 1)) t))`,
  GEN_TAC THEN SAC_ZAND_TAC THEN
  SUBGOAL_THEN
   `?mc. (!i. zcode (zmult (zsb (h10_xvar i) 1) m
                          (zfvar (zsb (h10_xvar i) 0) 0)
                          (zfvar (zsb (h10_xvar i) 0) 1)) = mc i) /\
         sigma1v (\v. v 1 = mc (v 0))`
   (X_CHOOSE_THEN `mc:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "mc") ASSUME_TAC)) THENL
   [EXISTS_TAC `\i. zcode (zmult (zsb (h10_xvar i) 1) m
                                 (zfvar (zsb (h10_xvar i) 0) 0)
                                 (zfvar (zsb (h10_xvar i) 0) 1))` THEN
    REWRITE_TAC[SAC_ZMULT_SIGMA1];
    ALL_TAC] THEN
  USE_THEN "zand" (fun th -> REWRITE_TAC[h10_qpt; zall; zcode; th]) THEN
  USE_THEN "mc" (fun th -> REWRITE_TAC[th]) THEN
  SAC_CODE_TAC[] THEN
  CONV_TAC(RAND_CONV(ABS_CONV sac_pull_conv)) THEN
  SIGMA1V_TAC[SAC_TVP_LAM]);;

let H10_QADD_SIGMA1 = prove
 (`sigma1v (\v. ?t u. v 0 = h10_gtcode t /\ v 1 = h10_gtcode u /\
                     v 3 = zcode (h10_qadd (h10_xvar (v 2)) t u))`,
  SAC_ZAND_TAC THEN SAC_CODE_TAC[h10_qadd] THEN
  CONV_TAC(RAND_CONV(ABS_CONV
   (BINDER_CONV(REWR_CONV RIGHT_EXISTS_AND_THM) THENC sac_pull_conv THENC
    BINDER_CONV(RAND_CONV sac_pull_conv)))) THEN
  SIGMA1V_TAC[SAC_TVP_LAM]);;

let H10_QONE_SIGMA1 = prove
 (`!P0. sigma1v (\v. v 1 = zcode (h10_qone (h10_xvar (v 0)) P0))`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[h10_qone; zcode] THEN SIGMA1V_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN SAC_ZAND_TAC THEN
  SAC_CODE_TAC[h10_qone; zfeqrat; zeqrat] THEN SIGMA1V_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The codes of the Phi and representation constraints.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Codes of the combinators.                                                 *)
(* ------------------------------------------------------------------------- *)

let SAD_ZCODE_ZNEG = prove
 (`!p. zcode(zneg p) = NPAIR 3 (NPAIR (NPAIR 1 1) (zcode p))`,
  REWRITE_TAC[zneg; zcode; SAB_ZICODE_NEG1]);;

let SAD_ZCODE_ZSUB = prove
 (`!p q. zcode(zsub p q) =
         NPAIR 2 (NPAIR (zcode p) (NPAIR 3 (NPAIR (NPAIR 1 1) (zcode q))))`,
  REWRITE_TAC[zsub; zcode; SAD_ZCODE_ZNEG]);;

(* ------------------------------------------------------------------------- *)
(* The graph of h10_tvp as a predicate variable.                             *)
(* ------------------------------------------------------------------------- *)

let SAD_TVPG = prove
 (`?tvpg. (!g P. tvpg g P <=> ?t. g = h10_gtcode t /\ P = zcode(h10_tvp t)) /\
          sigma1v (\v. tvpg (v 0) (v 1))`,
  EXISTS_TAC `\g P. ?t. g = h10_gtcode t /\ P = zcode(h10_tvp t)` THEN
  REWRITE_TAC[H10_TVP_SIGMA1]);;

let SAD_TVP_LIFT = prove
 (`!tvpg (Q:num->num->bool) g.
        (!g P. tvpg g P <=> ?t. g = h10_gtcode t /\ P = zcode(h10_tvp t))
        ==> ((?t. g = h10_gtcode t /\ Q (h10_gtcode t) (zcode(h10_tvp t))) <=>
             (?P. tvpg g P /\ Q g P))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* sad_tvp_lift_conv tvdef turns ?t. g = h10_gtcode t /\ R into              *)
(* ?P. tvpg g P /\ R', where R' has g for h10_gtcode t and P for             *)
(* zcode(h10_tvp t); tvdef is the defining property of tvpg. R may mention   *)
(* t only inside those two terms.                                            *)

let sad_tvp_lift_conv tvdef tm =
  let t,bod = dest_exists tm in
  let geq,rest = dest_conj bod in
  let g = lhs geq and gt = rhs geq in
  let pt = mk_comb(`zcode`,mk_comb(`h10_tvp`,t)) in
  let gv = genvar `:num` and pv = genvar `:num` in
  let q = mk_abs(gv,mk_abs(pv,subst [gv,gt; pv,pt] rest)) in
  let tvpg = repeat rator (lhs(snd(strip_forall(concl tvdef)))) in
  let th = MP (ISPECL [tvpg; q; g] SAD_TVP_LIFT) tvdef in
  CONV_RULE (BINOP_CONV(BINDER_CONV(RAND_CONV BETAS_CONV))) th;;

(* ------------------------------------------------------------------------- *)
(* Disjunctions over symbolic lists: codes by ITLIST, graphs by induction.   *)
(* ------------------------------------------------------------------------- *)

let SAD_ZANY_MAP1 = prove
 (`!X L. zcode(zany(MAP (\c. zsub X (ZConst c)) L)) =
         ITLIST (\c r. NPAIR 3 (NPAIR (NPAIR 2 (NPAIR (zcode X)
                   (NPAIR 3 (NPAIR (NPAIR 1 1) (NPAIR 1 (zicode c)))))) r))
                L (NPAIR 1 2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; zany; ITLIST; zcode; SAD_ZCODE_ZSUB; SZR_ZICODE_NUM;
                  ARITH]);;

let SAD_ZANY_MAP2 = prove
 (`!X Y L. zcode(zany(MAP (\ek. zsub X (ZMul (ZConst ek) Y)) L)) =
           ITLIST (\c r. NPAIR 3 (NPAIR (NPAIR 2 (NPAIR (zcode X)
                     (NPAIR 3 (NPAIR (NPAIR 1 1)
                       (NPAIR 3 (NPAIR (NPAIR 1 (zicode c)) (zcode Y)))))))
                     r))
                  L (NPAIR 1 2)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; zany; ITLIST; zcode; SAD_ZCODE_ZSUB; SZR_ZICODE_NUM;
                  ARITH]);;

let SAD_ITLIST1_SIGMA1 = prove
 (`!L. sigma1v (\v. v 1 =
         ITLIST (\c r. NPAIR 3 (NPAIR (NPAIR 2 (NPAIR (v 0)
                   (NPAIR 3 (NPAIR (NPAIR 1 1) (NPAIR 1 (zicode c)))))) r))
                L (NPAIR 1 2))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THEN SIGMA1V_TAC[]);;

let SAD_ITLIST2_SIGMA1 = prove
 (`!L. sigma1v (\v. v 2 =
         ITLIST (\c r. NPAIR 3 (NPAIR (NPAIR 2 (NPAIR (v 0)
                   (NPAIR 3 (NPAIR (NPAIR 1 1)
                     (NPAIR 3 (NPAIR (NPAIR 1 (zicode c)) (v 1))))))) r))
                L (NPAIR 1 2))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THEN SIGMA1V_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Phi.                                                                      *)
(* ------------------------------------------------------------------------- *)

let H10_QPHI_SIGMA1 = prove
 (`sigma1v (\v. ?t. v 0 = h10_gtcode t /\
                   v 2 = zcode (zphi (h10_xvar (v 1)) (h10_tvp t)))`,
  X_CHOOSE_THEN `zac:num->num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "zac") ASSUME_TAC) SAC_ZAND_CODE THEN
  X_CHOOSE_THEN `tvpg:num->num->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "tv") ASSUME_TAC) SAD_TVPG THEN
  USE_THEN "zac" (fun th -> REWRITE_TAC[th; zphi; zall; zany; MAP; zrv;
    h10_xvar; zphiden; zphieh; zphicurve; zphisq; znz; zcode;
    SAD_ZCODE_ZSUB; SAD_ZCODE_ZNEG; SAD_ZANY_MAP1]) THEN
  USE_THEN "tv" (fun th ->
    CONV_TAC(RAND_CONV(ABS_CONV(sad_tvp_lift_conv th)))) THEN
  SIGMA1V_TAC[SAD_ITLIST1_SIGMA1]);;

(* ------------------------------------------------------------------------- *)
(* The representation axiom.                                                 *)
(* ------------------------------------------------------------------------- *)

let SAD_UPTO_13 = prove
 (`list_of_seq (\i. i) 13 = [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12]`,
  CONV_TAC(LAND_CONV LIST_OF_SEQ_CONV) THEN REFL_TAC);;

let H10_QREPA_SIGMA1 = prove
 (`!alpha gam Kset.
     sigma1v (\v. ?A. v 1 = h10_gtcode A /\
                      v 3 = zcode (h10_qrepa alpha gam Kset
                                             (h10_xvar (v 2)) (v 0) A))`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `zac:num->num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "zac") ASSUME_TAC) SAC_ZAND_CODE THEN
  X_CHOOSE_THEN `tvpg:num->num->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "tv") ASSUME_TAC) SAD_TVPG THEN
  REWRITE_TAC[h10_qrepa; zrepv; SAD_UPTO_13; MAP; zrepnu; zmember; zcform;
              zslope; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  USE_THEN "zac" (fun th -> REWRITE_TAC[th; zall; zany; zrv; h10_xvar;
    h10_avar; h10_gtcode; h10_s1code; znz; zcode; SAD_ZCODE_ZSUB;
    SAD_ZCODE_ZNEG; SAD_ZANY_MAP2]) THEN
  USE_THEN "tv" (fun th ->
    CONV_TAC(RAND_CONV(ABS_CONV(sad_tvp_lift_conv th)))) THEN
  SIGMA1V_TAC[SAD_ITLIST2_SIGMA1]);;

(* ------------------------------------------------------------------------- *)
(* The code of the local tests constraint.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Primitive recursions as RTC, with one or two accumulators.                *)
(* ------------------------------------------------------------------------- *)

let SAE_RTC_REC = prove
 (`!(c:num->num) s.
      (!m. c (SUC m) = s m (c m))
      ==> !n y. RTC (\x z. ?m a. x = NPAIR m a /\ z = NPAIR (SUC m) (s m a))
                    (NPAIR 0 (c 0)) (NPAIR n y) <=> y = c n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[RTC_CASES_L; NPAIR_INJ; NOT_SUC; SUC_INJ]);;

let SAE_RTC_REC2 = prove
 (`!(c0:num->num) c1 s0 s1.
      (!m. c0 (SUC m) = s0 m (c0 m) (c1 m) /\
           c1 (SUC m) = s1 m (c0 m) (c1 m))
      ==> !n a b.
            RTC (\x z. ?m a b. x = NPAIR m (NPAIR a b) /\
                               z = NPAIR (SUC m) (NPAIR (s0 m a b)
                                                        (s1 m a b)))
                (NPAIR 0 (NPAIR (c0 0) (c1 0))) (NPAIR n (NPAIR a b)) <=>
            a = c0 n /\ b = c1 n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ONCE_REWRITE_TAC[RTC_CASES_L] THEN
  ASM_REWRITE_TAC[NPAIR_INJ; NOT_SUC; GSYM NOT_SUC; SUC_INJ] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Codes of the operations on pairs, through FST and SND, and of names.      *)
(* ------------------------------------------------------------------------- *)

let SAE_PAIR_CODE = prove
 (`(!c0 c1:int. FST (zfc c0 c1) = ZConst c0) /\
   (!c0 c1:int. SND (zfc c0 c1) = ZConst c1) /\
   (!nm j. FST (zfvar nm j) = ZVar (nm (NPAIR 0 j))) /\
   (!nm j. SND (zfvar nm j) = ZVar (nm (NPAIR 1 j))) /\
   (!p q. FST (zfadd p q) = ZAdd (FST p) (FST q)) /\
   (!p q. SND (zfadd p q) = ZAdd (SND p) (SND q)) /\
   (!p. FST (zfneg p) = zneg (FST p)) /\
   (!p. SND (zfneg p) = zneg (SND p)) /\
   (!p q. FST (zfsub p q) = ZAdd (FST p) (zneg (FST q))) /\
   (!p q. SND (zfsub p q) = ZAdd (SND p) (zneg (SND q))) /\
   (!p q. FST (zfmul p q) =
          ZAdd (ZMul (FST p) (FST q))
               (ZMul (ZConst(&2)) (ZMul (SND p) (SND q)))) /\
   (!p q. SND (zfmul p q) =
          ZAdd (ZMul (FST p) (SND q)) (ZMul (SND p) (FST q))) /\
   (!p. FST (zfconj p) = FST p) /\
   (!p. SND (zfconj p) = zneg (SND p)) /\
   (!b x y:zterm#zterm. FST (if b then x else y) =
                        if b then FST x else FST y) /\
   (!b x y:zterm#zterm. SND (if b then x else y) =
                        if b then SND x else SND y) /\
   (!b x y. zcode (if b then x else y) = if b then zcode x else zcode y) /\
   (!p q. zcode (zfeq p q) =
          zcode (zand (zsub (FST p) (FST q)) (zsub (SND p) (SND q))))`,
  REWRITE_TAC[FORALL_PAIR_THM; zfc; zfvar; zfadd; zfneg; zfsub; zfmul;
              zfconj; zfeq] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[]);;

let SAE_NAMES = prove
 (`(!nm k j. zsb nm k j = nm (NPAIR (k + 3) j)) /\
   (!i j. h10_xvar i j = NPAIR 1 (NPAIR i j))`,
  REWRITE_TAC[zsb; h10_xvar]);;

(* ------------------------------------------------------------------------- *)
(* The codes of zallr f n, zfsum f n and zfpow t n by RTC.                   *)
(* ------------------------------------------------------------------------- *)

let SAE_ZALLR_RTC = prove
 (`!zc. (!p q. zcode (zand p q) = zc (zcode p) (zcode q))
        ==> !f n y. y = zcode (zallr f n) <=>
                    RTC (\x z. ?m a. x = NPAIR m a /\
                                     z = NPAIR (SUC m) (zc a (zcode (f m))))
                        (NPAIR 0 (NPAIR 1 0)) (NPAIR n y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. zcode (zallr (f:num->zterm) n)`;
                 `\m a. (zc:num->num->num) a (zcode ((f:num->zterm) m))`]
                SAE_RTC_REC) THEN
  ASM_SIMP_TAC[zallr; zcode; SZR_ZICODE_NUM; MULT_CLAUSES]);;

let SAE_ZFSUM_RTC = prove
 (`!f n y.
     (y = zcode (FST (zfsum f n)) <=>
      ?b. RTC (\x z. ?m a b. x = NPAIR m (NPAIR a b) /\
                 z = NPAIR (SUC m)
                      (NPAIR (NPAIR 2 (NPAIR a (zcode (FST (f m)))))
                             (NPAIR 2 (NPAIR b (zcode (SND (f m)))))))
              (NPAIR 0 (NPAIR (NPAIR 1 0) (NPAIR 1 0)))
              (NPAIR n (NPAIR y b))) /\
     (y = zcode (SND (zfsum f n)) <=>
      ?a. RTC (\x z. ?m a b. x = NPAIR m (NPAIR a b) /\
                 z = NPAIR (SUC m)
                      (NPAIR (NPAIR 2 (NPAIR a (zcode (FST (f m)))))
                             (NPAIR 2 (NPAIR b (zcode (SND (f m)))))))
              (NPAIR 0 (NPAIR (NPAIR 1 0) (NPAIR 1 0)))
              (NPAIR n (NPAIR a y)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\n. zcode (FST (zfsum f n))`; `\n. zcode (SND (zfsum f n))`;
     `\m a b:num. NPAIR 2 (NPAIR a (zcode (FST ((f:num->zterm#zterm) m))))`;
     `\m a:num b. NPAIR 2 (NPAIR b (zcode (SND ((f:num->zterm#zterm) m))))`]
    SAE_RTC_REC2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[zfsum; SAE_PAIR_CODE; zcode]; ALL_TAC] THEN
  REWRITE_TAC[zfsum; SAE_PAIR_CODE; zcode; SZR_ZICODE_NUM; MULT_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]);;

let SAE_ZFPOW_RTC = prove
 (`!t n y.
     (y = zcode (FST (zfpow t n)) <=>
      ?b. RTC (\x z. ?m a b. x = NPAIR m (NPAIR a b) /\
            z = NPAIR (SUC m)
                 (NPAIR (NPAIR 2 (NPAIR (NPAIR 3 (NPAIR (zcode (FST t)) a))
                          (NPAIR 3 (NPAIR (NPAIR 1 4)
                                     (NPAIR 3 (NPAIR (zcode (SND t)) b))))))
                        (NPAIR 2 (NPAIR (NPAIR 3 (NPAIR (zcode (FST t)) b))
                                        (NPAIR 3 (NPAIR (zcode (SND t)) a))))))
              (NPAIR 0 (NPAIR (NPAIR 1 2) (NPAIR 1 0)))
              (NPAIR n (NPAIR y b))) /\
     (y = zcode (SND (zfpow t n)) <=>
      ?a. RTC (\x z. ?m a b. x = NPAIR m (NPAIR a b) /\
            z = NPAIR (SUC m)
                 (NPAIR (NPAIR 2 (NPAIR (NPAIR 3 (NPAIR (zcode (FST t)) a))
                          (NPAIR 3 (NPAIR (NPAIR 1 4)
                                     (NPAIR 3 (NPAIR (zcode (SND t)) b))))))
                        (NPAIR 2 (NPAIR (NPAIR 3 (NPAIR (zcode (FST t)) b))
                                        (NPAIR 3 (NPAIR (zcode (SND t)) a))))))
              (NPAIR 0 (NPAIR (NPAIR 1 2) (NPAIR 1 0)))
              (NPAIR n (NPAIR a y)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\n. zcode (FST (zfpow t n))`; `\n. zcode (SND (zfpow t n))`;
     `\m:num a b.
        NPAIR 2 (NPAIR (NPAIR 3 (NPAIR (zcode (FST (t:zterm#zterm))) a))
                       (NPAIR 3 (NPAIR (NPAIR 1 4)
                                  (NPAIR 3 (NPAIR (zcode (SND t)) b)))))`;
     `\m:num a b.
        NPAIR 2 (NPAIR (NPAIR 3 (NPAIR (zcode (FST (t:zterm#zterm))) b))
                       (NPAIR 3 (NPAIR (zcode (SND t)) a)))`]
    SAE_RTC_REC2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[zfpow; SAE_PAIR_CODE; zcode; SZR_ZICODE_NUM; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[zfpow; SAE_PAIR_CODE; zcode; SZR_ZICODE_NUM; ARITH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sigma-1 graphs of the recursions, for steps depending on a parameter.     *)
(* ------------------------------------------------------------------------- *)

let SAE_ZALLR_SIGMA1 = prove
 (`!zc f. (!p q. zcode (zand p q) = zc (zcode p) (zcode q)) /\
          sigma1v (\v. v 2 = zc (v 0) (v 1)) /\
          sigma1v (\v. v 2 = zcode (f (v 0) (v 1)))
          ==> sigma1v (\v. v 2 = zcode (zallr (f (v 0)) (v 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SAE_ZALLR_RTC th]) THEN
  SIGMA1V_TAC[]);;

let SAE_ZFSUM_SIGMA1 = prove
 (`!f. sigma1v (\v. v 3 = zcode (FST (f (v 0) (v 1) (v 2)))) /\
       sigma1v (\v. v 3 = zcode (SND (f (v 0) (v 1) (v 2))))
       ==> sigma1v (\v. v 3 = zcode (FST (zfsum (f (v 0) (v 1)) (v 2)))) /\
           sigma1v (\v. v 3 = zcode (SND (zfsum (f (v 0) (v 1)) (v 2))))`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SAE_ZFSUM_RTC] THEN
  CONJ_TAC THEN SIGMA1V_TAC[]);;

let SAE_ZFPOW_SIGMA1 = prove
 (`!t. sigma1v (\v. v 1 = zcode (FST (t (v 0)))) /\
       sigma1v (\v. v 1 = zcode (SND (t (v 0))))
       ==> sigma1v (\v. v 2 = zcode (FST (zfpow (t (v 0)) (v 1)))) /\
           sigma1v (\v. v 2 = zcode (SND (zfpow (t (v 0)) (v 1))))`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SAE_ZFPOW_RTC] THEN
  CONJ_TAC THEN SIGMA1V_TAC[]);;

let SAE_ZEXP_CODE = prove
 (`?ze. (!p n. zcode (zexp p n) = ze (zcode p) n) /\
        sigma1v (\v. v 2 = ze (v 0) (v 1))`,
  EXISTS_TAC `primrecp (\p. NPAIR 1 2) (\p m y. NPAIR 3 (NPAIR p y))` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[zexp; zcode; primrecp; SZR_ZICODE_NUM; ARITH];
    MATCH_MP_TAC SIGMA1V_PRIMREC THEN CONJ_TAC THEN SIGMA1V_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The truncated formal logarithm at the names of an instance p of           *)
(* h10_qtest: the inner sums (for w_n and d_n), the two conjunctions, the    *)
(* powers of t and the sum for l, each a Sigma-1 function of p and n.        *)
(* ------------------------------------------------------------------------- *)

(* Codes under zcode, FST and SND, with the code of zand labelled "zand".   *)

let SAE_FCODE_TAC =
  USE_THEN "zand" (fun th ->
    REWRITE_TAC[th; zcode; SAE_PAIR_CODE; SAE_NAMES; zrv; SAD_ZCODE_ZSUB;
                SAD_ZCODE_ZNEG; SZR_ZICODE_NUM; SAB_ZICODE_NEG1]);;

let SAE_ZFLOG_SIGMA1 = prove
 (`!c d e e'.
     sigma1v (\v. v 2 = zcode (zflog (zsb (zsb (h10_xvar (v 0)) c) d) (v 1)
                                     (zfvar (zsb (h10_xvar (v 0)) c) e)
                                     (zfvar (zsb (h10_xvar (v 0)) c) e')))`,
  REPEAT GEN_TAC THEN SAC_ZAND_TAC THEN
  MP_TAC(BETA_RULE(ISPEC
   `\p n i. zfmul (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 0 i))
                  (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 0 (n - 1 - i)))`
   SAE_ZFSUM_SIGMA1)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]; STRIP_TAC] THEN
  MP_TAC(BETA_RULE(ISPEC
   `\p n i. zfmul (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 0 i))
                  (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 1 (n - 1 - i)))`
   SAE_ZFSUM_SIGMA1)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]; STRIP_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`zc:num->num->num`;
   `\p n. zand
     (zfeq (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 0 n))
      (if n = 0 then zfc (&0) (&0)
       else zfadd (if n = 3 then zfc (&1) (&0) else zfc (&0) (&0))
             (zfmul (zfc (-- &11243) (&7950))
               (zfsum (\i. zfmul (zfvar (zsb (zsb (h10_xvar p) c) d)
                                        (NPAIR 0 i))
                                 (zfvar (zsb (zsb (h10_xvar p) c) d)
                                        (NPAIR 0 (n - 1 - i))))
                      n))))
     (zfeq (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 1 n))
      (if n = 0 then zfc (&1) (&0)
       else zfmul (zfc (-- &22486) (&15900))
              (zfsum (\i. zfmul (zfvar (zsb (zsb (h10_xvar p) c) d)
                                       (NPAIR 0 i))
                                (zfvar (zsb (zsb (h10_xvar p) c) d)
                                       (NPAIR 1 (n - 1 - i))))
                     n)))`] SAE_ZALLR_SIGMA1)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`zc:num->num->num`;
   `\p n. zfeq (zfmul (zfc (&(n + 1)) (&0))
                      (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 2 (n + 1))))
               (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 1 n))`]
   SAE_ZALLR_SIGMA1)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPEC `\p. zfvar (zsb (h10_xvar p) c) e`
   SAE_ZFPOW_SIGMA1)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]; STRIP_TAC] THEN
  MP_TAC(BETA_RULE(ISPEC
   `\p (n:num) m. zfmul (zfvar (zsb (zsb (h10_xvar p) c) d) (NPAIR 2 (m + 1)))
                        (zfpow (zfvar (zsb (h10_xvar p) c) e) (m + 1))`
   SAE_ZFSUM_SIGMA1)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[zflog] THEN SAE_FCODE_TAC THEN SIGMA1V_TAC[]);;

let SAE_ZFLOG_CODE = prove
 (`?fl. (!c d e e' p K.
          zcode (zflog (zsb (zsb (h10_xvar p) c) d) K
                       (zfvar (zsb (h10_xvar p) c) e)
                       (zfvar (zsb (h10_xvar p) c) e')) =
          fl c d e e' p K) /\
        (!c d e e'. sigma1v (\v. v 2 = fl c d e e' (v 0) (v 1)))`,
  EXISTS_TAC
   `\c d e e' p K. zcode (zflog (zsb (zsb (h10_xvar p) c) d) K
                                (zfvar (zsb (h10_xvar p) c) e)
                                (zfvar (zsb (h10_xvar p) c) e'))` THEN
  REWRITE_TAC[SAE_ZFLOG_SIGMA1]);;

(* ------------------------------------------------------------------------- *)
(* The local tests. The code of h10_qtest is computed in two passes: first   *)
(* through h10_qtest, ztests and zall to the codes of the parts, where the   *)
(* zflog codes are replaced before their names unfold, then everything else. *)
(* Abstracting the codes of A and y and of h10_tvp y gives the function qt.  *)
(* ------------------------------------------------------------------------- *)

let sae_qtest_defs =
  [zcode; zall; zptd; zformal; ztcoord; zinloc; zfdiv; zfnz; znz; zfeq;
   zfmul; zfadd; zfsub; zfneg; zfc; zfconj; zptv; zptconj; zfvar; zrv; zsb;
   h10_xvar; h10_tvp; h10_cvar; h10_avar; h10_gtcode; h10_s1code; h10_s2code;
   SAD_ZCODE_ZSUB; SAD_ZCODE_ZNEG; SZR_ZICODE_NUM; SAB_ZICODE_NEG1];;

let SAE_QTEST_CODE = prove
 (`?qt. (!c nu bt K A y p.
           zcode (h10_qtest (zsb (h10_xvar p) c) K nu bt A y) =
           qt c nu bt K (h10_gtcode A) (h10_gtcode y) p (zcode (h10_tvp y))) /\
        (!c nu bt.
           sigma1v (\v. v 5 = qt c nu bt (v 0) (v 1) (v 2) (v 3) (v 4)))`,
  SAC_ZAND_TAC THEN
  X_CHOOSE_THEN `ze:num->num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "zexp") ASSUME_TAC) SAE_ZEXP_CODE THEN
  X_CHOOSE_THEN `fl:num->num->num->num->num->num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "zflog") ASSUME_TAC) SAE_ZFLOG_CODE THEN
  USE_THEN "zand" (fun zand_th -> USE_THEN "zexp" (fun zexp_th ->
  USE_THEN "zflog" (fun zflog_th ->
    let th1 = REWRITE_CONV[h10_qtest; ztests; zall; zand_th; zflog_th]
      `zcode (h10_qtest (zsb (h10_xvar p) c) K nu bt A y)` in
    let th2 = CONV_RULE (RAND_CONV (REWRITE_CONV
                (zand_th :: zexp_th :: sae_qtest_defs))) th1 in
    let ga = `gA:num` and gy = `gy:num` and pv = `P:num` in
    let code = subst [ga,`h10_gtcode A`; gy,`h10_gtcode y`;
                      pv,`zcode (h10_tvp y)`] (rand(concl th2)) in
    if vfree_in `A:h10gt` code || vfree_in `y:h10gt` code
    then failwith "SAE_QTEST_CODE" else
    EXISTS_TAC (list_mk_abs([`c:num`; `nu:num`; `bt:bool`; `K:num`; ga; gy;
                             `p:num`; pv], code)) THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN CONV_TAC(RAND_CONV(REDEPTH_CONV BETA_CONV)) THEN
      ACCEPT_TAC th2;
      REPEAT GEN_TAC THEN CONV_TAC(REDEPTH_CONV BETA_CONV) THEN
      SIGMA1V_TAC[]]))));;

let H10_QREPB_SIGMA1 = prove
 (`sigma1v (\v. ?A y. v 1 = h10_gtcode A /\ v 2 = h10_gtcode y /\
                     v 4 = zcode (h10_qrepb (h10_xvar (v 3)) (v 0) A y))`,
  SAC_ZAND_TAC THEN
  X_CHOOSE_THEN `qt:num->num->bool->num->num->num->num->num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "qt") ASSUME_TAC) SAE_QTEST_CODE THEN
  USE_THEN "zand" (fun th -> USE_THEN "qt" (fun th' ->
    REWRITE_TAC[h10_qrepb; SAD_UPTO_13; MAP; zall; zcode; th; th'])) THEN
  CONV_TAC(RAND_CONV(ABS_CONV
   (BINDER_CONV(REWR_CONV RIGHT_EXISTS_AND_THM) THENC sac_pull_conv THENC
    BINDER_CONV(RAND_CONV sac_pull_conv)))) THEN
  SIGMA1V_TAC[SAC_TVP_LAM]);;

(* ------------------------------------------------------------------------- *)
(* The codes of a constraint's polynomial and of a test polynomial.          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The polynomial of a constraint instance.                                  *)
(* ------------------------------------------------------------------------- *)

let SAF_QC_ABS = prove
 (`!QPT QADD QONE QREPA QREPB QPHI ZREN.
     sigma1v (\v. QPT (v 0) (v 1) (v 2)) /\
     sigma1v (\v. QADD (v 0) (v 1) (v 2) (v 3)) /\
     sigma1v (\v. QONE (v 0) (v 1)) /\
     sigma1v (\v. QREPA (v 0) (v 1) (v 2) (v 3)) /\
     sigma1v (\v. QREPB (v 0) (v 1) (v 2) (v 3) (v 4)) /\
     sigma1v (\v. QPHI (v 0) (v 1) (v 2)) /\
     sigma1v (\v. ZREN (v 0) (v 1))
     ==> sigma1v
          (\v. ?y0. ZREN (v 0) y0 /\
               ((?g. v 1 = NPAIR 0 g /\ QPT g (v 2) (v 3)) \/
                (?g h. v 1 = NPAIR 1 (NPAIR g h) /\ QADD g h (v 2) (v 3)) \/
                (v 1 = NPAIR 2 0 /\ QONE (v 2) (v 3)) \/
                (?K g y. v 1 = NPAIR 3 (NPAIR K g) /\ QREPA K g (v 2) y /\
                         (K = 0 /\ v 3 = zcode(ZConst(&0)) \/
                          ~(K = 0) /\ v 3 = y)) \/
                (?K g h y. v 1 = NPAIR 4 (NPAIR K (NPAIR g h)) /\
                           QREPB K g h (v 2) y /\
                           (K = 0 /\ v 3 = zcode(ZConst(&0)) \/
                            ~(K = 0) /\ v 3 = y)) \/
                (?g. v 1 = NPAIR 5 g /\ QPHI g (v 2) (v 3)) \/
                (v 1 = NPAIR 6 0 /\ v 3 = y0)))`,
  SIGMA1V_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The test polynomial of a list: the fold as an RTC.                        *)
(* ------------------------------------------------------------------------- *)

let SAF_TP_ABS = prove
 (`!QC ZREN.
     sigma1v (\v. QC (v 0) (v 1) (v 2) (v 3)) /\
     sigma1v (\v. ZREN (v 0) (v 1))
     ==> sigma1v
          (\v. (?y0. ZREN (v 0) y0) /\
               ?j. RTC (\a b. ?n k i y c q.
                                a = NPAIR n (NPAIR k (NPAIR (SUC i) y)) /\
                                b = NPAIR n (NPAIR (NPAIR c k)
                                      (NPAIR i (NPAIR 2
                                        (NPAIR (NPAIR 3 (NPAIR q q))
                                               (NPAIR 3 (NPAIR y y)))))) /\
                                QC n c i q)
                       (NPAIR (v 0) (NPAIR 0 (NPAIR j (zcode (ZConst (&0))))))
                       (NPAIR (v 0) (NPAIR (v 1) (NPAIR 0 (v 2)))))`,
  SIGMA1V_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Preimages of Sigma-1 sets.                                                *)
(* ------------------------------------------------------------------------- *)

(* Preimages of Sigma-1 sets under a Sigma-1 relation are Sigma-1.          *)

let SAG_SIGMA1_COMPOSE = prove
 (`!G d. sigma1v (\v. G (v 0) (v 1) (v 2)) /\ definable_by (SIGMA 1) d
         ==> definable_by (SIGMA 1) {n | ?b k. G n b k /\ k IN d}`,
  REWRITE_TAC[GEN `s:num->bool` (SPECL [`s:num->bool`; `0`] SIGMA1V_DEFINABLE);
    IN_ELIM_THM] THEN SIGMA1V_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10qundec_iface;;
type_invention_error := ellport_h10qundec_tie;;
