(* ------------------------------------------------------------------------- *)
(* The slack bound procedure for the tensor-network diagonal: the tactic     *)
(* DIAG_BOUND_TAC.                                                           *)
(*                                                                           *)
(* - What it proves: coarse inequalities x <= y or x < y (also x >= y, x >   *)
(*   y) between natural number expressions built from literals, plus, times, *)
(*   small powers, max, subtraction and division (coarsely), and the scale   *)
(*   quantities tr_tensor_diagonal_scale_B s i (i a closed evaluable index), *)
(*   tr_tensor_diagonal_scale_T s and tr_tensor_diagonal_scale_N s.          *)
(* - How: two passes (direct, then log). x is bounded above and y below by   *)
(*   single monomials c T pow t B b N pow n (direct mode) or by two to the   *)
(*   power of such monomials (log mode), and the grades (n,b,t,c) are        *)
(*   compared lexicographically with the rules of                            *)
(*   Tensor/tr_tensor_diagonal_bound_core.ml. Results are memoized per term, *)
(*   so subterms are bounded once.                                           *)
(* - Form (an OCaml tactic, no constants or theorems): DIAG_BOUND_TAC :      *)
(*   thm -> thm list -> thm list -> tactic. DIAG_BOUND_TAC sth ups lows,     *)
(*   where sth is a theorem tr_tensor_diagonal_scale s, and ups, lows are    *)
(*   hint theorems. Typical use: DISCH_THEN(fun th -> DIAG_BOUND_TAC th []   *)
(*   []) on a goal tr_tensor_diagonal_scale s ==> x <= y, or DIAG_BOUND_TAC  *)
(*   (ASSUME tr_tensor_diagonal_scale s) [ASSUME h] [] when                  *)
(*   tr_tensor_diagonal_scale s and h are assumptions of the goal.           *)
(* - Hints: inequalities a <= b, a < b, a >= b or a > b over num (strictness *)
(*   ignored). An upper hint is used when a term equal to its left side is   *)
(*   bounded from above; a lower hint when a term equal to its right side is *)
(*   bounded from below; the first matching hint wins. Do not create cycles. *)
(*   A hint may be universally quantified; its matched side is then matched  *)
(*   by first-order instantiation (it must not be a bare quantified          *)
(*   variable).                                                              *)
(* - Unfolding: the tactic unfolds by itself only beta-redexes, SUC,         *)
(*   tr_tensor_diagonal_scale_L, tr_tensor_diagonal_scale_n,                 *)
(*   tr_tensor_diagonal_scale_D, tr_tensor_diagonal_peak,                    *)
(*   tr_tensor_diagonal_gap and tr_tensor_diagonal_horizon. Other            *)
(*   definitions are passed as equation hints |- a = b (in either list,      *)
(*   possibly quantified), used left to right for upper and lower bounds     *)
(*   alike, and in the evaluation of closed terms; or rewrite the goal       *)
(*   first. Equation hints are tried before the arithmetic cases, the        *)
(*   built-in unfoldings after them.                                         *)
(* - Closed evaluation (indices of tr_tensor_diagonal_scale_B, exponents in  *)
(*   direct mode, constant differences and quotients) has size caps          *)
(*   (operands of at most about 200000 bits, exponents of at most 6000), and *)
(*   each step is proved by NUM_REDUCE_CONV. Literals in log mode are        *)
(*   bounded by powers of two of at most 5000 bits.                          *)
(* - The tactic builds an ordinary HOL proof from the lemmas of              *)
(*   Tensor/tr_tensor_diagonal_bound_core.ml. Its derived rules are local to *)
(*   the closure; the values of tr_tensor_diagonal_horizon,                  *)
(*   tr_tensor_diagonal_peak and tr_tensor_diagonal_gap are computed once    *)
(*   when this file is loaded. On failure the message has the form:          *)
(*   DIAG_BOUND_TAC failed. Direct: ... Log: ...                             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound_core.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ---- derived forms of the core rules, proved once at load time ---- *)
let DIAG_BOUND_TAC_R_T = prove
 (`!x y. tr_tensor_diagonal_bound_core_r T x y <=> x <= y`,
   REWRITE_TAC[tr_tensor_diagonal_bound_core_r]);;

let DIAG_BOUND_TAC_R_F = prove
 (`!x y. tr_tensor_diagonal_bound_core_r F x y <=> y <= x`,
   REWRITE_TAC[tr_tensor_diagonal_bound_core_r]);;

let DIAG_BOUND_TAC_MUL_D = prove
 (`!s up x y n1 b1 t1 c1 n2 b2 t2 c2 n b t c.
     (n1 + n2 = n /\ b1 + b2 = b /\ t1 + t2 = t /\ c1 * c2 = c) /\
     tr_tensor_diagonal_bound_core_r up x (tr_tensor_diagonal_bound_core_v s (n1,b1,t1,c1)) /\
     tr_tensor_diagonal_bound_core_r up y (tr_tensor_diagonal_bound_core_v s (n2,b2,t2,c2))
     ==> tr_tensor_diagonal_bound_core_r up (x * y) (tr_tensor_diagonal_bound_core_v s (n,b,t,c))`,
  ASM_SMT_TAC[tr_tensor_diagonal_bound_core_g_mul; TR_TENSOR_DIAGONAL_BOUND_CORE_R_MUL]);;

let DIAG_BOUND_TAC_POW_D = prove
 (`!s up x k n b t c n' b' t' c'.
     (n * k = n' /\ b * k = b' /\ t * k = t' /\ c EXP k = c') /\
     tr_tensor_diagonal_bound_core_r up x (tr_tensor_diagonal_bound_core_v s (n,b,t,c))
     ==> tr_tensor_diagonal_bound_core_r up (x EXP k) (tr_tensor_diagonal_bound_core_v s
       (n',b',t',c'))`,
  ASM_SMT_TAC[tr_tensor_diagonal_bound_core_g_pow; TR_TENSOR_DIAGONAL_BOUND_CORE_R_POW]);;

let DIAG_BOUND_TAC_ADD_D = prove
 (`!s up x y n b t p q c.
     p + q = c /\
     tr_tensor_diagonal_bound_core_r up x (tr_tensor_diagonal_bound_core_v s (n,b,t,p)) /\
     tr_tensor_diagonal_bound_core_r up y (tr_tensor_diagonal_bound_core_v s (n,b,t,q))
     ==> tr_tensor_diagonal_bound_core_r up (x + y) (tr_tensor_diagonal_bound_core_v s (n,b,t,c))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC) THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `up:bool`; `x:num`; `y:num`; `(n:num,b:num,t:num,0)`;
                `p:num`; `q:num`] TR_TENSOR_DIAGONAL_BOUND_CORE_R_ADD) THEN
  REWRITE_TAC[tr_tensor_diagonal_bound_core_g_coef]);;

let DIAG_BOUND_TAC_LMUL_D = prove
 (`!s up x y n b t p q c.
     p + q = c /\
     tr_tensor_diagonal_bound_core_r up x (2 EXP tr_tensor_diagonal_bound_core_v s (n,b,t,p)) /\
     tr_tensor_diagonal_bound_core_r up y (2 EXP tr_tensor_diagonal_bound_core_v s (n,b,t,q))
     ==> tr_tensor_diagonal_bound_core_r up (x * y) (2 EXP tr_tensor_diagonal_bound_core_v s
       (n,b,t,c))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC) THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `up:bool`; `x:num`; `y:num`; `(n:num,b:num,t:num,0)`;
                `p:num`; `q:num`] TR_TENSOR_DIAGONAL_BOUND_CORE_L_MUL) THEN
  REWRITE_TAC[tr_tensor_diagonal_bound_core_g_coef]);;

let DIAG_BOUND_TAC_LPOW_D = prove
 (`!s up x y n1 b1 t1 c1 n2 b2 t2 c2 n b t c.
     (n1 + n2 = n /\ b1 + b2 = b /\ t1 + t2 = t /\ c1 * c2 = c) /\
     tr_tensor_diagonal_bound_core_r up x (2 EXP tr_tensor_diagonal_bound_core_v s (n1,b1,t1,c1)) /\
     tr_tensor_diagonal_bound_core_r up y (tr_tensor_diagonal_bound_core_v s (n2,b2,t2,c2))
     ==> tr_tensor_diagonal_bound_core_r up (x EXP y) (2 EXP tr_tensor_diagonal_bound_core_v s
       (n,b,t,c))`,
  ASM_SMT_TAC[tr_tensor_diagonal_bound_core_g_mul; TR_TENSOR_DIAGONAL_BOUND_CORE_L_POW]);;

let DIAG_BOUND_TAC_ZEROS_D = prove
 (`!s n1 b1 t1 n2 b2 t2.
     tr_tensor_diagonal_bound_core_v s (n1,b1,t1,0) <= tr_tensor_diagonal_bound_core_v s
       (n2,b2,t2,0)`,
  REWRITE_TAC[tr_tensor_diagonal_bound_core_v; MULT_CLAUSES; LE_REFL]);;

let DIAG_BOUND_TAC_TWO_LE = prove
 (`!a b. a <= b ==> 2 EXP a <= 2 EXP b`,
  REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;

let DIAG_BOUND_TAC_LT_ZERO = prove
 (`!s n1 b1 t1 n2 b2 t2 c2.
     tr_tensor_diagonal_scale s /\ 0 < c2
     ==> tr_tensor_diagonal_bound_core_v s (n1,b1,t1,0) < tr_tensor_diagonal_bound_core_v s
       (n2,b2,t2,c2)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_LT_OF_DOM; tr_tensor_diagonal_bound_core_dom]);;

let DIAG_BOUND_TAC_LT_N = prove
 (`!s n1 b1 t1 c1 n2 b2 t2 c2.
     tr_tensor_diagonal_scale s /\ 0 < c2 /\ n1 < n2 /\ b1 < tr_tensor_diagonal_horizon /\ t1 <
       tr_tensor_diagonal_horizon /\
     c1 <= tr_tensor_diagonal_horizon
     ==> tr_tensor_diagonal_bound_core_v s (n1,b1,t1,c1) < tr_tensor_diagonal_bound_core_v s
       (n2,b2,t2,c2)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_LT_OF_DOM; tr_tensor_diagonal_bound_core_dom]);;

let DIAG_BOUND_TAC_LT_B = prove
 (`!s n b1 t1 c1 b2 t2 c2.
     tr_tensor_diagonal_scale s /\ 0 < c2 /\ b1 < b2 /\ t1 < tr_tensor_diagonal_horizon /\ c1 <=
       tr_tensor_diagonal_horizon
     ==> tr_tensor_diagonal_bound_core_v s (n,b1,t1,c1) < tr_tensor_diagonal_bound_core_v s
       (n,b2,t2,c2)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_LT_OF_DOM; tr_tensor_diagonal_bound_core_dom]);;

let DIAG_BOUND_TAC_LT_T = prove
 (`!s n b t1 c1 t2 c2.
     tr_tensor_diagonal_scale s /\ 0 < c2 /\ t1 < t2 /\ c1 <= tr_tensor_diagonal_horizon
     ==> tr_tensor_diagonal_bound_core_v s (n,b,t1,c1) < tr_tensor_diagonal_bound_core_v s
       (n,b,t2,c2)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_LT_OF_DOM; tr_tensor_diagonal_bound_core_dom]);;

let DIAG_BOUND_TAC_LT_C = prove
 (`!s n b t c1 c2.
     tr_tensor_diagonal_scale s /\ c1 < c2
     ==> tr_tensor_diagonal_bound_core_v s (n,b,t,c1) < tr_tensor_diagonal_bound_core_v s
       (n,b,t,c2)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BOUND_CORE_LT_OF_DOM; tr_tensor_diagonal_bound_core_dom]);;

let DIAG_BOUND_TAC_SUB_LE = ARITH_RULE `!m n. m - n <= m`;;

let DIAG_BOUND_TAC_MAX1 = ARITH_RULE `!m n. m <= MAX m n`;;

let DIAG_BOUND_TAC_MAX2 = ARITH_RULE `!m n. n <= MAX m n`;;

let DIAG_BOUND_TAC_MAX_LE = ARITH_RULE `!m n p. m <= p /\ n <= p ==> MAX m n <= p`;;

let DIAG_BOUND_TAC : thm -> thm list -> thm list -> tactic =
  (* the huge constants, evaluated once *)
  let HNUM = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) tr_tensor_diagonal_horizon
  and PNUM = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) tr_tensor_diagonal_peak
  and GNUM = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) tr_tensor_diagonal_gap in
  let LT_N' = REWRITE_RULE[HNUM] DIAG_BOUND_TAC_LT_N
  and LT_B' = REWRITE_RULE[HNUM] DIAG_BOUND_TAC_LT_B
  and LT_T' = REWRITE_RULE[HNUM] DIAG_BOUND_TAC_LT_T in
  (* ---- terms and numbers ---- *)
  let op2 tm = rator (rator tm) in
  let add_tm = op2 `(1:num) + 1` and mul_tm = op2 `(1:num) * 1`
  and exp_tm = op2 `(1:num) EXP 1` and sub_tm = op2 `(1:num) - 1`
  and div_tm = op2 `(1:num) DIV 1` and max_tm = op2 `MAX (1:num) 1`
  and le_tm = op2 `(1:num) <= 1` and lt_tm = op2 `(1:num) < 1`
  and ge_tm = op2 `(1:num) >= 1` and gt_tm = op2 `(1:num) > 1` in
  let v_tm = `tr_tensor_diagonal_bound_core_v` and bb_tm = `tr_tensor_diagonal_scale_B` and tt_tm = `tr_tensor_diagonal_scale_T`
  and nn_tm = `tr_tensor_diagonal_scale_N` and sc_tm = `tr_tensor_diagonal_scale` and two_tm = `2`
  and one_tm = `1` and num_ty = `:num` in
  let i2n = Num.num_of_int in
  let zero = i2n 0 and one = i2n 1 and two = i2n 2 in
  let pw2 k = power_num two (i2n k) in
  let p6001 = pw2 6001 in
  let hnum = dest_numeral (rand (concl HNUM)) in
  let log2 n =
    if n <=/ one then 0 else
    let rec grow k = if pw2 k >/ n then k else grow (2 * k) in
    let rec bs lo hi =
      if hi - lo <= 1 then lo else
      let mid = (lo + hi) / 2 in
      if pw2 mid <=/ n then bs mid hi else bs lo mid in
    bs 0 (grow 1) in
  let fmtn n = let k = log2 n in
    if k <= 100 then string_of_num n else "~2^" ^ string_of_int k in
  let fmtg (n,b,t,c) =
    "(N^" ^ fmtn n ^ " * B(" ^ fmtn b ^ ") * T^" ^ fmtn t ^ " * " ^ fmtn c ^ ")" in
  let short tm =
    let st = string_of_term tm in
    if String.length st > 300 then String.sub st 0 300 ^ "..." else st in
  let dbin op tm = try Some (dest_binop op tm) with Failure _ -> None in
  let mk_grade (n,b,t,c) =
    mk_pair (mk_numeral n, mk_pair (mk_numeral b, mk_pair (mk_numeral t, mk_numeral c))) in
  let up_tm up = if up then `T` else `F` in
  let nump tm = EQT_ELIM (NUM_REDUCE_CONV tm) in
  (* r-theorems: |- tr_tensor_diagonal_bound_core_r up x z *)
  let dest_r tm =
    let f, z = dest_comb tm in let f2, x = dest_comb f in (rand f2, x, z) in
  let cx th = let _, x, _ = dest_r (concl th) in x in
  let to_r up th =
    let l, r = dest_binop le_tm (concl th) in
    if up then EQ_MP (SYM (SPECL [l; r] DIAG_BOUND_TAC_R_T)) th
    else EQ_MP (SYM (SPECL [r; l] DIAG_BOUND_TAC_R_F)) th in
  let of_r up th =
    let _, x, z = dest_r (concl th) in
    EQ_MP (SPECL [x; z] (if up then DIAG_BOUND_TAC_R_T else DIAG_BOUND_TAC_R_F)) th in
  let rtrans th1 th2 =
    let u, x, y = dest_r (concl th1) and _, _, z = dest_r (concl th2) in
    MP (SPECL [u; x; y; z] TR_TENSOR_DIAGONAL_BOUND_CORE_R_TRANS) (CONJ th1 th2) in
  let of_eq up e =
    let x, y = dest_eq (concl e) in
    MP (SPECL [up_tm up; x; y] TR_TENSOR_DIAGONAL_BOUND_CORE_R_OF_EQ) e in
  (* grades: 4-tuples of numbers (n,b,t,c) *)
  let gc (_,_,_,c) = c in
  let gcoef (n,b,t,_) c = (n,b,t,c) in
  let geq (n1,b1,t1,c1) (n2,b2,t2,c2) =
    n1 =/ n2 && b1 =/ b2 && t1 =/ t2 && c1 =/ c2 in
  let same_deg a b = geq (gcoef a zero) (gcoef b zero) in
  let gmul (n1,b1,t1,c1) (n2,b2,t2,c2) = (n1 +/ n2, b1 +/ b2, t1 +/ t2, c1 */ c2) in
  let gpow (n,b,t,c) k = (n */ k, b */ k, t */ k, power_num c k) in
  let lexle (n1,b1,t1,c1) (n2,b2,t2,c2) =
    if c1 =/ zero then true else if c2 =/ zero then false
    else if not (n1 =/ n2) then n1 </ n2
    else if not (b1 =/ b2) then b1 </ b2
    else if not (t1 =/ t2) then t1 </ t2
    else c1 <=/ c2 in
  let dom (n1,b1,t1,c1) (n2,b2,t2,c2) =
    (c1 =/ zero && c2 >/ zero) ||
    (c2 >/ zero &&
     ((n1 </ n2 && b1 </ hnum && t1 </ hnum && c1 <=/ hnum) ||
      (n1 =/ n2 &&
       ((b1 </ b2 && t1 </ hnum && c1 <=/ hnum) ||
        (b1 =/ b2 &&
         ((t1 </ t2 && c1 <=/ hnum) || (t1 =/ t2 && c1 </ c2))))))) in
  (* equations used as unfoldings: |- !vs. l = r *)
  let prep_spec th =
    let th' = SPEC_ALL th in
    (subtract (frees (concl th')) (frees (concl th)), th') in
  let builtin =
    map prep_spec [HNUM; PNUM; GNUM; tr_tensor_diagonal_scale_L; tr_tensor_diagonal_scale_n; tr_tensor_diagonal_scale_D; ADD1] in
  let match_side vs pat th side x =
    if vs = [] then (if aconv pat x then Some th else None) else
    try
      let i = term_match (subtract (frees pat) vs) pat x in
      let th' = INSTANTIATE i th in
      if aconv (side (concl th')) x then Some th' else None
    with Failure _ -> None in
  let find_eq eqs x =
    let rec go = function
      | [] -> None
      | (vs, th) :: rest ->
          (match match_side vs (lhs (concl th)) th lhs x with
           | Some e -> Some e | None -> go rest) in
    go eqs in
  let mk_hint up th =
    let vs, th0 = prep_spec th in
    let c = concl th0 in
    let is_eq, th1 =
      if is_eq c then true, th0
      else if is_binop le_tm c then false, th0
      else if is_binop lt_tm c then false, MATCH_MP LT_IMP_LE th0
      else if is_binop ge_tm c then false, GEN_REWRITE_RULE I [GE] th0
      else if is_binop gt_tm c then false, MATCH_MP LT_IMP_LE (GEN_REWRITE_RULE I [GT] th0)
      else failwith "DIAG_BOUND_TAC: a hint must be a num inequality or equation" in
    let l, r = if is_eq then dest_eq (concl th1) else dest_binop le_tm (concl th1) in
    if type_of l <> num_ty then failwith "DIAG_BOUND_TAC: a hint must be about :num" else
    let pat = if is_eq || up then l else r in
    if mem pat vs then failwith "DIAG_BOUND_TAC: the matched side of a hint is a variable" else
    (up, is_eq, vs, pat, th1) in
  fun sth ups lows ->
    let s =
      try let f, a = dest_comb (concl sth) in if f = sc_tm then a else fail ()
      with Failure _ -> failwith "DIAG_BOUND_TAC: first argument must be |- tr_tensor_diagonal_scale s" in
    let hints = map (mk_hint true) ups @ map (mk_hint false) lows in
    let user_eqs = mapfilter (fun (_, e, vs, _, th) -> if e then (vs, th) else fail ()) hints in
    let unfolds = user_eqs @ builtin in
    let vterm g = mk_comb (mk_comb (v_tm, s), mk_grade g) in
    let ve log g = if log then mk_comb (mk_comb (exp_tm, two_tm), vterm g) else vterm g in
    let check_scale s' =
      if not (aconv s' s) then failwith "scale mismatch" in
    (* ve a <= ve b, or < when strict *)
    let lt_proof ((n1,b1,t1,c1) as a) ((n2,b2,t2,c2) as b) =
      let ap lem args =
        let th = SPECL (s :: map mk_numeral args) lem in
        let ants = conjuncts (lhand (concl th)) in
        MP th (end_itlist CONJ (sth :: map nump (tl ants))) in
      if c1 =/ zero && c2 >/ zero then ap DIAG_BOUND_TAC_LT_ZERO [n1; b1; t1; n2; b2; t2; c2]
      else if n1 </ n2 then ap LT_N' [n1; b1; t1; c1; n2; b2; t2; c2]
      else if b1 </ b2 then ap LT_B' [n1; b1; t1; c1; b2; t2; c2]
      else if t1 </ t2 then ap LT_T' [n1; b1; t1; c1; t2; c2]
      else (ignore (a, b); ap DIAG_BOUND_TAC_LT_C [n1; b1; t1; c1; c2]) in
    let cmp log strict a b =
      if not strict && geq a b then SPEC (ve log a) LE_REFL
      else if dom a b then
        (let h = lt_proof a b in
         let h = if log then MP (SPECL [vterm a; vterm b] TR_TENSOR_DIAGONAL_BOUND_CORE_TWO_LT) h else h in
         if strict then h else MATCH_MP LT_IMP_LE h)
      else if not strict && gc a =/ zero && gc b =/ zero then
        (let (n1,b1,t1,_) = a and (n2,b2,t2,_) = b in
         let h = SPECL (s :: map mk_numeral [n1; b1; t1; n2; b2; t2]) DIAG_BOUND_TAC_ZEROS_D in
         if log then MP (SPECL [vterm a; vterm b] DIAG_BOUND_TAC_TWO_LE) h else h)
      else failwith ("not enough slack comparing " ^ fmtg a ^ " to " ^ fmtg b) in
    (* certificates: (grade, |- tr_tensor_diagonal_bound_core_r up x (ve log grade)) *)
    let change_grade (log, up) (g0, pr) g =
      if geq g0 g then (g0, pr) else
      let h = if up then cmp log false g0 g else cmp log false g g0 in
      (g, rtrans pr (to_r up h)) in
    let trans_c up h (g, pr) = (g, rtrans (to_r up h) pr) in
    let retarget up e (g, pr) = (g, rtrans (of_eq up e) pr) in
    let unit_coef ((_, up) as m) ((g, _) as a) =
      let (n,b,t,c) = g in
      if c <=/ one then a
      else if up then change_grade m a (n, b, t +/ one, one)
      else change_grade m a (n, b, t, one) in
    let trim m ((g, _) as a) = if gc g >=/ p6001 then unit_coef m a else a in
    let align ((_, up) as m) a b =
      let ga = fst a and gb = fst b in
      if same_deg ga gb then (a, b) else
      let newc c = if c =/ zero || not up then zero else one in
      if lexle ga gb then (change_grade m a (gcoef gb (newc (gc ga))), b)
      else (a, change_grade m b (gcoef ga (newc (gc gb)))) in
    let top_pair m a b =
      if lexle (fst a) (fst b) then (change_grade m a (fst b), b)
      else (a, change_grade m b (fst a)) in
    let add_grades ((log, up) as m) a b =
      let a, b = align m a b in
      let ((n,bb,t,p), apr) = a and ((_,_,_,q), bpr) = b in
      let c = p +/ q in
      let th = SPECL ([s; up_tm up; cx apr; cx bpr] @ map mk_numeral [n; bb; t; p; q; c])
                     (if log then DIAG_BOUND_TAC_LMUL_D else DIAG_BOUND_TAC_ADD_D) in
      ((n,bb,t,c), MP th (CONJ (nump (lhand (lhand (concl th)))) (CONJ apr bpr))) in
    let mul_like lem up (ga, apr) (gb, bpr) =
      let (n1,b1,t1,c1) = ga and (n2,b2,t2,c2) = gb in
      let (n,bb,t,c) as g = gmul ga gb in
      let th = SPECL ([s; up_tm up; cx apr; cx bpr] @
                      map mk_numeral [n1; b1; t1; c1; n2; b2; t2; c2; n; bb; t; c]) lem in
      let eqs = map nump (conjuncts (lhand (lhand (concl th)))) in
      (g, MP th (CONJ (end_itlist CONJ eqs) (CONJ apr bpr))) in
    let lit_direct up x c =
      ((zero, zero, zero, c), of_eq up (SPECL [s; x] TR_TENSOR_DIAGONAL_BOUND_CORE_V_LIT)) in
    let lit_cert (log, up) x c =
      if not log then lit_direct up x c
      else if up then
        (let z = if c <=/ one then zero else i2n (log2 (c -/ one) + 1) in
         if z <=/ i2n 5000 then
           (let th = SPECL [s; x; mk_numeral z] TR_TENSOR_DIAGONAL_BOUND_CORE_L_LIT_HI in
            ((zero, zero, zero, z), to_r true (MP th (nump (lhand (concl th))))))
         else ((zero, zero, zero, c), to_r true (SPECL [s; x] TR_TENSOR_DIAGONAL_BOUND_CORE_L_LIT_HI_PRIME)))
      else if c =/ zero then failwith "cannot take lower bound on log(0)"
      else
        (let z = i2n (min (log2 c) 5000) in
         let th = SPECL [s; x; mk_numeral z] TR_TENSOR_DIAGONAL_BOUND_CORE_L_LIT_LO in
         ((zero, zero, zero, z), to_r false (MP th (nump (lhand (concl th)))))) in
    let log_add m a b =
      let a, b = top_pair m a b in
      let g = fst a in
      let y = vterm g in
      let h = MP (SPECL [cx (snd a); cx (snd b); y] TR_TENSOR_DIAGONAL_BOUND_CORE_L_ADD)
                 (CONJ (of_r true (snd a)) (of_r true (snd b))) in
      let z = mk_comb (mk_comb (add_tm, y), one_tm) in
      let d = add_grades (false, true) (g, to_r true (SPEC y LE_REFL))
                (lit_direct true one_tm one) in
      let two = MP (SPECL [`T`; z; vterm (fst d)] TR_TENSOR_DIAGONAL_BOUND_CORE_R_TWO) (snd d) in
      trans_c true h (fst d, two) in
    let either up pa pb fa fb =
      let attempt f = try Some (f ()) with Failure _ -> None in
      match attempt fa with
      | None -> trans_c up pb (fb ())
      | Some a ->
          (match attempt fb with
           | Some b when lexle (fst a) (fst b) -> trans_c up pb b
           | _ -> trans_c up pa a) in
    let from_scale (log, up) kind i =
      if kind = 0 then
        (if log then ((zero, zero, one, i), of_eq up (SPECL [s; mk_numeral i] TR_TENSOR_DIAGONAL_BOUND_CORE_L_B))
         else ((zero, i, zero, one), of_eq up (SPECL [s; mk_numeral i] TR_TENSOR_DIAGONAL_BOUND_CORE_V_B)))
      else if kind = 1 then
        (if log then ((zero, i2n 1000000, zero, one), of_eq up (SPEC s TR_TENSOR_DIAGONAL_BOUND_CORE_L_N))
         else ((one, zero, zero, one), of_eq up (SPEC s TR_TENSOR_DIAGONAL_BOUND_CORE_V_N)))
      else if log then
        (if up then ((zero, zero, one, one), to_r true (SPEC s TR_TENSOR_DIAGONAL_BOUND_CORE_L_T))
         else ((zero, zero, zero, zero), to_r false (MP (SPEC s TR_TENSOR_DIAGONAL_BOUND_CORE_L_T_LO) sth)))
      else ((zero, zero, one, one), of_eq up (SPEC s TR_TENSOR_DIAGONAL_BOUND_CORE_V_T)) in
    let hint_match (hup, is_eq, vs, pat, th) up x =
      if not is_eq && hup <> up then None else
      let side = if is_eq || up then lhand else rand in
      match match_side vs pat th side x with
      | Some th' -> Some (is_eq, th') | None -> None in
    let find_hint up x =
      let rec go = function
        | [] -> None
        | h :: rest -> (match hint_match h up x with Some r -> Some r | None -> go rest) in
      go hints in
    fun (asl, w) ->
      let tbl = Hashtbl.create 97 and ntbl = Hashtbl.create 97 in
      (* closed evaluation: Some (value, |- x = numeral) *)
      let rec num_eval x =
        if frees x <> [] then None else
        try Hashtbl.find ntbl x with Not_found ->
        let r = num_eval_core x in Hashtbl.add ntbl x r; r
      and num_eval_core x =
        if is_numeral x then Some (dest_numeral x, REFL x) else
        let bin op lim a b =
          match num_eval a with None -> None | Some (c, tha) ->
          match num_eval b with None -> None | Some (d, thb) ->
          if lim c d then None else
          let th1 = MK_COMB (AP_TERM op tha, thb) in
          let th = TRANS th1 (NUM_REDUCE_CONV (rand (concl th1))) in
          Some (dest_numeral (rand (concl th)), th) in
        let lim2 c d = log2 c + log2 d > 200000 in
        let limp c d = d >/ i2n 6000 || i2n (log2 c + 1) */ d >/ i2n 200000 in
        let rec go = function
          | [] ->
              (match find_eq unfolds x with
               | Some e ->
                   (match num_eval (rand (concl e)) with
                    | Some (c, th) -> Some (c, TRANS e th) | None -> None)
               | None -> None)
          | (op, lim) :: rest ->
              (match dbin op x with Some (a, b) -> bin op lim a b | None -> go rest) in
        go [add_tm, lim2; mul_tm, lim2; sub_tm, lim2; div_tm, lim2; max_tm, lim2;
            exp_tm, limp] in
      let num_strict x =
        match num_eval x with
        | Some r -> r
        | None -> failwith ("expected evaluable constant here: " ^ short x) in
      let rec derive ((log, up) as m) x =
        let key = (log, up, x) in
        match (try Some (Hashtbl.find tbl key) with Not_found -> None) with
        | Some None -> failwith ("recursion or cached failure at " ^ short x)
        | Some (Some c) -> c
        | None ->
            Hashtbl.replace tbl key None;
            let c = trim m (derive_core m x) in
            Hashtbl.replace tbl key (Some c); c
      and derive_core ((log, up) as m) x =
        match find_hint up x with
        | Some (true, e) -> retarget up e (derive m (rand (concl e)))
        | Some (false, h) ->
            let other = if up then rand (concl h) else lhand (concl h) in
            trans_c up h (derive m other)
        | None ->
        if is_numeral x then lit_cert m x (dest_numeral x) else
        match dbin add_tm x with
        | Some (y, z) ->
            if not log then
              (let a = derive m y in let b = derive m z in add_grades m a b)
            else if not up then
              either up (SPECL [y; z] LE_ADD) (SPECL [y; z] LE_ADDR)
                (fun () -> derive m y) (fun () -> derive m z)
            else (let a = derive m y in let b = derive m z in log_add m a b)
        | None ->
        match dbin mul_tm x with
        | Some (y, z) ->
            let a = derive m y in
            let b = derive m z in
            if log then add_grades m a b else mul_like DIAG_BOUND_TAC_MUL_D up a b
        | None ->
        match dbin exp_tm x with
        | Some (y, z) ->
            if log then
              (let a = derive m y in
               let b = derive (false, up) z in
               mul_like DIAG_BOUND_TAC_LPOW_D up a b)
            else
              (let k, zeq = num_strict z in
               if k >/ i2n 6000 then failwith "exponent exceeds cap in direct mode" else
               let a = derive m y in
               let a = if k */ i2n (log2 (gc (fst a)) + 1) >/ i2n 15000
                       then unit_coef m a else a in
               let (ga, apr) = a in
               let (n,bb,t,c) = ga in
               let (n',b',t',c') as g = gpow ga k in
               let th = SPECL ([s; up_tm up; cx apr; mk_numeral k] @
                               map mk_numeral [n; bb; t; c; n'; b'; t'; c']) DIAG_BOUND_TAC_POW_D in
               let eqs = map nump (conjuncts (lhand (lhand (concl th)))) in
               let cert = (g, MP th (CONJ (end_itlist CONJ eqs) apr)) in
               if is_numeral z then cert
               else retarget up (AP_TERM (mk_comb (exp_tm, y)) zeq) cert)
        | None ->
        match dbin max_tm x with
        | Some (y, z) ->
            if not up then
              either up (SPECL [y; z] DIAG_BOUND_TAC_MAX1) (SPECL [y; z] DIAG_BOUND_TAC_MAX2)
                (fun () -> derive m y) (fun () -> derive m z)
            else
              (let a = derive m y in
               let b = derive m z in
               let a, b = top_pair m a b in
               let g = fst a in
               (g, to_r true (MP (SPECL [y; z; ve log g] DIAG_BOUND_TAC_MAX_LE)
                                 (CONJ (of_r true (snd a)) (of_r true (snd b))))))
        | None ->
        match dbin sub_tm x with
        | Some (y, z) ->
            (match num_eval x with
             | Some (c, xeq) -> retarget up xeq (lit_cert m (rand (concl xeq)) c)
             | None ->
                 if up then trans_c up (SPECL [y; z] DIAG_BOUND_TAC_SUB_LE) (derive m y)
                 else failwith ("cannot bound difference below " ^ short x))
        | None ->
        match dbin div_tm x with
        | Some (y, z) ->
            (match num_eval x with
             | Some (c, xeq) -> retarget up xeq (lit_cert m (rand (concl xeq)) c)
             | None ->
                 if up then trans_c up (SPECL [y; z] DIV_LE) (derive m y)
                 else failwith ("cannot bound quotient below " ^ short x))
        | None ->
        match dbin bb_tm x with
        | Some (s', i) ->
            check_scale s';
            let k, ieq = num_strict i in
            let cert = from_scale m 0 k in
            if is_numeral i then cert
            else retarget up (AP_TERM (mk_comb (bb_tm, s)) ieq) cert
        | None ->
        if is_comb x && rator x = nn_tm then
          (check_scale (rand x); from_scale m 1 zero)
        else if is_comb x && rator x = tt_tm then
          (check_scale (rand x); from_scale m 2 zero)
        else
        match find_eq unfolds x with
        | Some e -> retarget up e (derive m (rand (concl e)))
        | None ->
            if is_comb x && is_abs (rator x) then
              (let e = BETA_CONV x in retarget up e (derive m (rand (concl e))))
            else failwith ("unsupported term " ^ short x) in
      let prove_ineq log strict x y =
        Hashtbl.reset tbl;
        let a = derive (log, true) x in
        let b = derive (log, false) y in
        let h = cmp log strict (fst a) (fst b) in
        let xa = of_r true (snd a) and yb = of_r false (snd b) in
        if strict then MATCH_MP LET_TRANS (CONJ xa (MATCH_MP LTE_TRANS (CONJ h yb)))
        else MATCH_MP LE_TRANS (CONJ xa (MATCH_MP LE_TRANS (CONJ h yb))) in
      let w' = try rand (concl (GEN_REWRITE_CONV I [GE; GT] w)) with Failure _ -> w in
      let strict, x, y =
        match dbin le_tm w' with
        | Some (x, y) -> false, x, y
        | None ->
            (match dbin lt_tm w' with
             | Some (x, y) -> true, x, y
             | None -> failwith "DIAG_BOUND_TAC: expected a num inequality goal") in
      let th =
        try prove_ineq false strict x y with Failure a ->
        try prove_ineq true strict x y with Failure b ->
        failwith ("DIAG_BOUND_TAC failed. Direct: " ^ a ^ ". Log: " ^ b) in
      let th = if w' == w then th
               else EQ_MP (SYM (GEN_REWRITE_CONV I [GE; GT] w)) th in
      ACCEPT_TAC th (asl, w);;
