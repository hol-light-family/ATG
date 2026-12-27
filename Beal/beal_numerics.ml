(* ========================================================================= *)
(* Rational interval arithmetic for closed real terms. Every result is a     *)
(* theorem obtained by inference; nothing is assumed.                        *)
(*                                                                           *)
(* Files: Beal/beal_numerics_a.ml (the lemmas), Beal/beal_numerics_b.ml      *)
(* (the rules, in OCaml) and this file (the interface). A file that uses     *)
(* the tool needs Beal/beal_numerics.ml; that needs nothing but              *)
(* Beal/pbeal_prelude.ml.                                                    *)
(*                                                                           *)
(* THE CLASS OF TERMS: closed terms of type real built from                  *)
(*   numerals &n, rational constants &a / &b and -- &a / &b, decimals,       *)
(*   &e for a closed expression e of natural numbers, as &(2 EXP 74),        *)
(*   -- + - * / inv abs max min,                                             *)
(*   x pow n       (n a closed natural number),                              *)
(*   sqrt x, exp x,                                                          *)
(*   log x         (the enclosure of x must be positive),                    *)
(*   x rpow y      (the enclosure of x must be positive; any x when y is a   *)
(*                  numeral &n),                                             *)
(*   root n x      (n a positive numeral).                                   *)
(* The conventions of HOL Light apply: sqrt and root n are odd functions,    *)
(* and inv(&0) = &0, x / &0 = &0 for the exact constant zero. inv x and      *)
(* x / y fail when the enclosure of the argument contains zero without       *)
(* being that constant.                                                      *)
(*                                                                           *)
(* INTERFACE (in the examples, terms are between double quotes where the     *)
(* OCaml text has backquotes).                                               *)
(*                                                                           *)
(* beal_num_interval : int -> term -> thm                                    *)
(*   beal_num_interval p tm returns |- l <= tm /\ tm <= u, where l and u     *)
(*   are rational constants in the form of REAL_RAT_REDUCE_CONV and p is     *)
(*   the working precision in bits. Subterms without sqrt, exp, log, rpow,   *)
(*   root are evaluated exactly (then l = u), as long as the constants have  *)
(*   at most 4 (p + 8) significant bits. After every transcendental step     *)
(*   the ends are dyadic rationals with about p + 8 bits, rounded outward;   *)
(*   the ends of an enclosure are rounded again when they pass twice that    *)
(*   size or get a large odd denominator. A logarithm of a number close to   *)
(*   1 is computed with p bits of relative precision.                        *)
(*     beal_num_interval 40 "log(&2)" =                                      *)
(*       |- &195103586505167 / &281474976710656 <= log (&2) /\               *)
(*          log (&2) <= &195103586505169 / &281474976710656                  *)
(*     beal_num_interval 40 "sqrt(&4) + &2 pow 10 / &3" =                    *)
(*       |- &1030 / &3 <= sqrt (&4) + &2 pow 10 / &3 /\                      *)
(*          sqrt (&4) + &2 pow 10 / &3 <= &1030 / &3                         *)
(*                                                                           *)
(* BEAL_NUM_RULE : term -> thm          BEAL_NUM_TAC : tactic                *)
(*   For closed goals s <= t, s < t, s >= t, s > t, the negations of these   *)
(*   and conjunctions of them: both sides are enclosed with 40, 80, 160 and  *)
(*   320 bits (the list is the reference beal_num_precisions) until the      *)
(*   upper end for the smaller side is below the lower end for the larger    *)
(*   side. Definitions must be unfolded first.                               *)
(*     BEAL_NUM_RULE "&693147 / &1000000 < log(&2)"                          *)
(*     BEAL_NUM_RULE "&60 <= &191 * log(&2) /\ sqrt(&2) < &3 / &2"           *)
(*     prove("&2 * &22362 / &100000 <=                                       *)
(*            &2 * (exp(--(log(&4 / &3) / &4) / &2) * sqrt(&4) *             *)
(*                  sqrt((&1 - &2 / &4) * (&2 * &1 - (&1 - &2 / &4))) -      *)
(*                  &1) / (&4 - &1)",                                        *)
(*           BEAL_NUM_TAC)                                                   *)
(*   Failures: "BEAL_NUM_RULE: the inequality is false" when the enclosures  *)
(*   show that; "BEAL_NUM_RULE: not certified with 320 bits" when they still *)
(*   overlap (always the case when the two sides are equal real numbers,     *)
(*   unless both are evaluated exactly).                                     *)
(*                                                                           *)
(* BEAL_NUM_FACTS_TAC : int -> term list -> tactic                           *)
(*   BEAL_NUM_FACTS_TAC p [t1; ...; tn] puts the theorems                    *)
(*   beal_num_interval p ti in front of the goal (MP_TAC), for goals with    *)
(*   variables that linear arithmetic then finishes:                         *)
(*     prove("!L. &74 * log(&2) <= L                                         *)
(*                ==> ~(&54638 / &100000 * L <=                              *)
(*                      (log(&2) + L) / &2 + &2020 / &1000)",                *)
(*           GEN_TAC THEN BEAL_NUM_FACTS_TAC 20 ["log(&2)"] THEN             *)
(*           REAL_ARITH_TAC)                                                 *)
(*   (a small p gives short constants, which REAL_ARITH_TAC likes).          *)
(*                                                                           *)
(* METHOD. exp at a dyadic point z in (0,1]: the Taylor series in fixed      *)
(* point; only lower bounds of the terms and of the partial sums are         *)
(* computed (one multiplication and one division with remainder for each     *)
(* term), the upper bounds follow from an error bound known in advance       *)
(* (BEAL_NUM_EXP_STEP) and the remainder 2 z^n / n! (BEAL_NUM_EXP_SERIES).   *)
(* Larger arguments by halving and squaring, negative ones by inversion,     *)
(* an interval of arguments by monotonicity. log x: a scaling by 2^e, a      *)
(* guess g of log(x / 2^e) from OCaml floats (refined by Newton steps on     *)
(* OCaml integers above 50 bits), one enclosure of exp g and the bounds      *)
(* 1 - 1/y <= log y <= y - 1 at y = x / (2^e exp g) (BEAL_NUM_LOG_LEMMA);    *)
(* e log 2 from an enclosure of log 2 made once for each precision. sqrt     *)
(* and root n (n <= 12) by powers of the bounds, found by integer roots;     *)
(* x rpow y as exp(y * log x); root n for n > 12 as exp(log x / &n).         *)
(*                                                                           *)
(* WHAT IS KEPT BETWEEN CALLS: the enclosure of log 2 for each precision,    *)
(* and a table, by precision and term, of the results for sqrt, exp, log,    *)
(* root n at rational constants of at most 64 bits (log(&2), sqrt(&3),       *)
(* ...); beal_num_reset_cache() empties the table. Nothing else.             *)
(*                                                                           *)
(* TIMES (bytecode toplevel; first call, nothing in the table), in           *)
(* milliseconds:                                                             *)
(*   bits                      40       80      160      320                 *)
(*   log(&13 / &16)             9       35      190     1040                 *)
(*   log(&3)                   25       90      460     2500                 *)
(*   exp(-- &1 / &3)           10       41      211     1125                 *)
(*   exp(&1)                    6       14       40      126                 *)
(*   sqrt(&2)                   2      3.5        9       24                 *)
(* (log(&3) contains the enclosure of log 2, made once for each precision:   *)
(* 17, 58, 280, 1400 ms). A logarithm with 40 bits is 12 terms of the        *)
(* series: for each, one multiplication of a 48 bit number by a shrinking    *)
(* one (0.25 ms on average) and four small operations on numerals (0.2 ms    *)
(* together), then the comparison with the argument (1 ms); the big          *)
(* multiplications (NUM_MULT_CONV, quadratic) take over at higher            *)
(* precisions. A goal with 9-digit rationals, two or three logarithms and a  *)
(* square root takes 35 to 45 ms the first time and 10 to 17 ms when its     *)
(* logarithms are in the table: that is the rational arithmetic of the ends  *)
(* (REAL_RAT_ADD_CONV, REAL_RAT_MUL_CONV, 0.5 to 1.2 ms for each             *)
(* operation).                                                               *)
(*                                                                           *)
(* LIMITS. No variables. exp: arguments up to 2048 in absolute value         *)
(* (reference beal_num_exp_limit). pow: exponents up to 1000000 (above 6,    *)
(* and when the exact power would be too long, by repeated squaring with     *)
(* rounding). An exact constant with more than 4 (p + 8) significant bits    *)
(* is rounded, so an identity between large exact numbers may need the next  *)
(* precision. Equations are not handled.                                     *)
(*                                                                           *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_numerics_a.ml";;
needs "Beal/beal_numerics_b.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part 12. The interface.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_num_interval p tm =
  if p < 1 then failwith "beal_num_interval: the precision must be positive"
  else if type_of tm <> beal_num_real_ty
  then failwith "beal_num_interval: not a real term" else
  let th,_,_ = beal_num_iv_of(beal_num_enc p (Hashtbl.create 64) tm) in th;;

let beal_num_precisions = ref [40; 80; 160; 320];;

let BEAL_NUM_RULE =
  let le_rule = beal_num_mk_rule BEAL_NUM_CMP_LE
  and lt_rule = beal_num_mk_rule BEAL_NUM_CMP_LT
  and ge_th = REAL_ARITH `(y:real) <= x <=> x >= y`
  and gt_th = REAL_ARITH `(y:real) < x <=> x > y`
  and nle_th = REAL_ARITH `(y:real) < x <=> ~(x <= y)`
  and nlt_th = REAL_ARITH `(y:real) <= x <=> ~(x < y)`
  and xv = `x:real` and yv = `y:real` in
  (* the failures that a higher precision may repair *)
  let retry = ["beal_num: cannot invert"; "beal_num: log of an interval";
               "beal_num: rpow needs"]
  and starts m pre =
    String.length m >= String.length pre &&
    String.sub m 0 (String.length pre) = pre in
  let atom strict s t =
    let rec attempt msg ps =
      match ps with
        [] -> failwith msg
      | p::rest ->
          let res =
            try
              let memo = Hashtbl.create 64 in
              let ths,ls,us = beal_num_iv_of(beal_num_enc p memo s) in
              let tht,lt,ut = beal_num_iv_of(beal_num_enc p memo t) in
              if (if strict then us </ lt else us <=/ lt) then
                let tus = rand(rand(concl ths))
                and tlt = lhand(lhand(concl tht)) in
                let cmp = if strict then beal_num_rat_lt tus tlt
                          else beal_num_rat_le tus tlt in
                Some((if strict then lt_rule else le_rule) [s;t;tus;tlt]
                       (CONJ (CONJUNCT2 ths) (CONJ cmp (CONJUNCT1 tht))))
              else if (if strict then ls >=/ ut else ls >/ ut) then
                failwith "BEAL_NUM_RULE: the inequality is false"
              else None
            with Failure m ->
              if rest <> [] && exists (starts m) retry then None
              else failwith m in
          match res with
            Some th -> th
          | None ->
              attempt ("BEAL_NUM_RULE: not certified with " ^
                       string_of_int p ^ " bits") rest in
    attempt "BEAL_NUM_RULE: no precision given" (!beal_num_precisions) in
  let rec rule tm =
    match tm with
      Comb(Comb(Const("/\\",_),a),b) -> CONJ (rule a) (rule b)
    | Comb(Comb(Const("real_le",_),s),t) -> atom false s t
    | Comb(Comb(Const("real_lt",_),s),t) -> atom true s t
    | Comb(Comb(Const("real_ge",_),s),t) ->
        EQ_MP (INST [s,xv; t,yv] ge_th) (atom false t s)
    | Comb(Comb(Const("real_gt",_),s),t) ->
        EQ_MP (INST [s,xv; t,yv] gt_th) (atom true t s)
    | Comb(Const("~",_),Comb(Comb(Const("real_le",_),s),t)) ->
        EQ_MP (INST [s,xv; t,yv] nle_th) (atom true t s)
    | Comb(Const("~",_),Comb(Comb(Const("real_lt",_),s),t)) ->
        EQ_MP (INST [s,xv; t,yv] nlt_th) (atom false t s)
    | _ ->
        failwith "BEAL_NUM_RULE: expected inequalities between real terms" in
  rule;;

let (BEAL_NUM_TAC:tactic) =
  fun (asl,w) -> ACCEPT_TAC (BEAL_NUM_RULE w) (asl,w);;

let BEAL_NUM_FACTS_TAC p tms =
  MAP_EVERY (fun tm -> MP_TAC(beal_num_interval p tm)) tms;;
