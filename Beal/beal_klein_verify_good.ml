(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the charts and the good prime       *)
(* certificates of the certificate check (Beal/beal_klein_verify.ml).        *)
(*                                                                           *)
(* For the chart (A,d) of a candidate (q,h,t,j) and an integer vector z the  *)
(* three values in the test beal_klein_elimination_test are multiples of     *)
(* powers of the volume by polynomials in the invariants:                    *)
(*   q_A(z) = K,  h_A(z) = d^2 H,  t9_A(z) = 9 d^6 T.                        *)
(* For the vectors that the certificates use these identities are proved     *)
(* here once (modulo the syzygy j^2 = rhs(q,h,t)), by running the            *)
(* straight-line programs of q, h, t9 on polynomials:                        *)
(*   chart m <> 0, z = (0,0,1): K, H, T = beal_kv_poly_kw, _hw, _tw          *)
(*     (BEAL_KLEIN_VERIFY_M10_E3_Q, _H, _T; 6, 11 and 46 terms);             *)
(*   z = (1,0,0), charts m <> 0 and m = 0 <> j: K, H, T = q, h, t            *)
(*     (BEAL_KLEIN_VERIFY_M10_E1_Q ... BEAL_KLEIN_VERIFY_M01_E1_T).          *)
(* Moreover (BEAL_KLEIN_VERIFY_REDUCTION) with m = h^3 + 2 q t and           *)
(* D = (h^2 - 108 q^3) (h^2 + 4 q^3):                                        *)
(*   (2q)^2 K, (2q)^3 H, (2q)^8 T  are in the ideal (D, m),                  *)
(* so that a prime p with p | m, p | D, p not dividing 2 q divides K, H, T.  *)
(* The lemmas BEAL_KLEIN_VERIFY_GOOD_M10_E3, _GOOD_M10_E1, _GOOD_M01_E1      *)
(* reduce a good prime certificate to a few facts on the candidate itself    *)
(* (numbers of at most 60 bits): the volume d and the 15 entries of A (up to *)
(* 58 bits) are never computed. BEAL_KLEIN_VERIFY_GOOD_GEN is the general    *)
(* case (8 certificates), by the tests themselves.                           *)
(* The polynomials were found by ordinary computation; the proofs do not     *)
(* depend on that.                                                           *)
(*                                                                           *)
(* Priority: int.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 42 phrases of this file are kept.   *)

needs "Beal/beal_klein_verify_tools.ml";;

prioritize_num();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The polynomials K, H, T of the vector (0,0,1) in the chart m <> 0 and the *)
(* cofactors of (2q)^e X = D * E + m * C.                                    *)
(* ------------------------------------------------------------------------- *)

(* a polynomial in q, h, t from the list of its terms (coefficient,          *)
(* exponents of q, h, t); built without the term parser, which is slow       *)

let beal_kv_mk_poly (l:(string * int * int * int) list) : term =
  let q = `q:int` and h = `h:int` and t = `t:int` in
  let lit s =
    if String.get s 0 = '-' then
      beal_kv_lit (minus_num (num_of_string
                     (String.sub s 1 (String.length s - 1))))
    else beal_kv_lit (num_of_string s) in
  let pw v k = if k = 1 then v
               else mk_comb(mk_comb(beal_kv_pow_tm,v),mk_small_numeral k) in
  let mono (c,a,b,e) =
    let fs = (if a > 0 then [pw q a] else []) @
             (if b > 0 then [pw h b] else []) @
             (if e > 0 then [pw t e] else []) in
    end_itlist (fun x y -> mk_binop beal_kv_mul_tm x y) (lit c :: fs) in
  end_itlist (fun x y -> mk_binop beal_kv_add_tm x y) (map mono l);;

let beal_kv_poly_kw = beal_kv_mk_poly
  [("-3",1,0,2); ("3",0,3,1); ("24",3,1,1); ("237",2,4,0); ("1908",5,2,0);
   ("3888",8,0,0)];;

let beal_kv_poly_ke = beal_kv_mk_poly
  [("-9",1,2,0); ("-36",4,0,0)];;

let beal_kv_poly_kc = beal_kv_mk_poly
  [("-6",2,0,1); ("9",1,3,0); ("48",4,1,0)];;

let beal_kv_poly_hw = beal_kv_mk_poly
  [("5",0,1,3); ("1140",2,2,2); ("-4536",5,0,2); ("381",1,5,1);
   ("32220",4,3,1); ("159408",7,1,1); ("49",0,8,0); ("8216",3,6,0);
   ("157896",6,4,0); ("1096416",9,2,0); ("2519424",12,0,0)];;

let beal_kv_poly_he = beal_kv_mk_poly
  [("-5",0,6,0); ("628",3,4,0); ("-9072",6,2,0); ("-46656",9,0,0)];;

let beal_kv_poly_hc = beal_kv_mk_poly
  [("20",2,1,2); ("-10",1,4,1); ("4560",4,2,1); ("-18144",7,0,1);
   ("5",0,7,0); ("-756",3,5,0); ("137952",6,3,0); ("637632",9,1,0)];;

let beal_kv_poly_tw = beal_kv_mk_poly
  [("-1",0,0,8); ("-1278",2,1,7); ("9449",1,4,6); ("-560160",4,2,6);
   ("-692064",7,0,6); ("2324",0,7,5); ("868066",3,5,5);
   ("-46010808",6,3,5); ("-388481184",9,1,5); ("-685521",2,8,4);
   ("36009276",5,6,4); ("-2047092912",8,4,4); ("-13875307776",11,2,4);
   ("-27481876992",14,0,4); ("-325954",1,11,3); ("-104221946",4,9,3);
   ("31776336",7,7,3); ("-25653498336",10,5,3); ("-269771523840",13,3,3);
   ("-611947934208",16,1,3); ("-28567",0,14,2); ("-32672653",3,12,2);
   ("-5707650952",6,10,2); ("-29600081424",9,8,2); ("-4667372928",12,6,2);
   ("-1753241967360",15,4,2); ("-14778175279104",18,2,2);
   ("-29269015289856",21,0,2); ("-1687266",2,15,1); ("-1305798306",5,13,1);
   ("-123386470968",8,11,1); ("-1550662434432",11,9,1);
   ("-4512771273600",14,7,1); ("22997584447488",17,5,1);
   ("154243531155456",20,3,1); ("235915316011008",23,1,1);
   ("84035",1,18,0); ("-56818342",4,16,0); ("-14673360772",7,14,0);
   ("-1074336327648",10,12,0); ("-21641424775488",13,10,0);
   ("-203099178477312",16,8,0); ("-1025812848006144",19,6,0);
   ("-2840171990372352",22,4,0); ("-3960838310068224",25,2,0);
   ("-2056589122535424",28,0,0)];;

let beal_kv_poly_te = beal_kv_mk_poly
  [("-1",0,20,0); ("21656",3,18,0); ("-9299472",6,16,0);
   ("1465212416",9,14,0); ("-94990733824",12,12,0);
   ("1495525183488",15,10,0); ("45847580663808",18,8,0);
   ("359020096782336",21,6,0); ("1261361194795008",24,4,0);
   ("2053768012627968",27,2,0); ("1218719480020992",30,0,0)];;

let beal_kv_poly_tc = beal_kv_mk_poly
  [("-128",7,0,7); ("64",6,3,6); ("-163584",9,1,6); ("-32",5,6,5);
   ("1291264",8,4,5); ("-71700480",11,2,5); ("-88584192",14,0,5);
   ("16",4,9,4); ("-348160",7,7,4); ("146962688",10,5,4);
   ("-5845091328",13,3,4); ("-49725591552",16,1,4); ("-8",3,12,3);
   ("174080",6,10,3); ("-161228032",9,8,3); ("7531732992",12,6,3);
   ("-237165096960",15,4,3); ("-1776039395328",18,2,3);
   ("-3517680254976",21,0,3); ("4",2,15,2); ("-87040",5,13,2);
   ("38891904",8,11,2); ("-17106275584",11,9,2); ("122649919488",14,7,2);
   ("-2395628089344",17,5,2); ("-32771914924032",20,3,2);
   ("-78329335578624",23,1,2); ("-2",1,18,1); ("43520",4,16,1);
   ("-23102528",7,14,1); ("4371038208",10,12,1); ("-791904281600",13,10,1);
   ("-2590996377600",16,8,1); ("15788533727232",19,6,1);
   ("-185250304032768",22,4,1); ("-1891606435725312",25,2,1);
   ("-3746433957101568",28,0,1); ("1",0,21,0); ("-21760",3,19,0);
   ("11551264",6,17,0); ("-2401489152",9,15,0); ("228809957632",12,13,0);
   ("-14497970095104",15,11,0); ("-206379058470912",18,9,0);
   ("-485009571004416",21,7,0); ("3889494027141120",24,5,0);
   ("21616388966449152",27,3,0); ("30197160449409024",30,1,0)];;


(* ------------------------------------------------------------------------- *)
(* The charts and the structural identities of the good prime certificates.  *)
(* ------------------------------------------------------------------------- *)

let beal_kv_m_tm = `(h:int) pow 3 + &2 * q * t`;;
let beal_kv_rhs_tm = rand(concl(SPEC_ALL beal_klein_iinvdata_rhs));;
let beal_kv_d_tm = `((h:int) pow 2 - &108 * q pow 3) * (h pow 2 + &4 * q pow 3)`;;

let BEAL_KLEIN_VERIFY_SELECT = prove
 (`(!q h t j. ~(h pow 3 + &2 * q * t = &0)
              ==> beal_klein_elimination_select (q,h,t,j) =
                  (beal_klein_iinvdata_mainform (q,h,t,j) (&1) (&0),
                   h pow 3 + &2 * q * t)) /\
   (!q h t j. h pow 3 + &2 * q * t = &0 /\ ~(j = &0)
              ==> beal_klein_elimination_select (q,h,t,j) =
                  (beal_klein_iinvdata_mainform (q,h,t,j) (&0) (&1),j)) /\
   (!q h t j. h pow 3 + &2 * q * t = &0 /\ j = &0
              ==> beal_klein_elimination_select (q,h,t,j) =
                  (beal_klein_iinvdata_sideform (q,h,t,j),
                   --(&52 * h pow 2 * q pow 2 + h * t + &216 * q pow 5)))`,
  ASM_SMT_TAC[beal_klein_elimination_select; beal_klein_iinvdata_m;
    beal_klein_iinvdata_n]);;

(* the chart tensors with normalized polynomial entries *)

let beal_kv_chart_m10 =
  beal_kv_chart_poly `beal_klein_iinvdata_mainform (q,h,t,j) (&1) (&0)`
and beal_kv_chart_m01 =
  beal_kv_chart_poly `beal_klein_iinvdata_mainform (q,h,t,j) (&0) (&1)`
and beal_kv_chart_side =
  beal_kv_chart_poly `beal_klein_iinvdata_sideform (q,h,t,j)`;;

(* |- X (chart) (vector) = polynomial, X one of beal_klein_iform_q, _h, _t9 *)

let beal_kv_chart_value (chart:thm) (slp:thm) (vec:term list) : thm =
  let entries = striplist dest_pair (rand(concl chart)) in
  let th = beal_kv_symbolic_syz
             (zip (entries @ vec) (beal_kv_form_vars @ beal_kv_xyz)) slp in
  let (c,args) = strip_comb(lhand(concl th)) in
  let vtm = el 1 args in
  TRANS (AP_THM (AP_TERM c chart) vtm) th;;

let beal_kv_e1 = [`&1:int`;`&0:int`;`&0:int`]
and beal_kv_e3 = [`&0:int`;`&0:int`;`&1:int`];;

(* |- j pow 2 = rhs ==> X (chart) (vector) = rhs' *)

let beal_kv_struct (chart:thm) (slp:thm) (vec:term list) (rhs:term) : thm =
  let th = beal_kv_chart_value chart slp vec in
  let th2 = prove(mk_imp(beal_kv_syz_tm,mk_eq(rand(concl th),rhs)),
                  CONV_TAC INT_RING) in
  DISCH beal_kv_syz_tm (TRANS th (UNDISCH th2));;

let beal_kv_mk_mul a b = mk_binop beal_kv_mul_tm a b;;
let beal_kv_mk_pow a k = mk_comb(mk_comb(beal_kv_pow_tm,a),mk_small_numeral k);;

(* chart m10, vector e3 *)

let BEAL_KLEIN_VERIFY_M10_E3_Q = beal_kv_struct beal_kv_chart_m10
  BEAL_KLEIN_VERIFY_Q_VAL beal_kv_e3 beal_kv_poly_kw;;
let BEAL_KLEIN_VERIFY_M10_E3_H = beal_kv_struct beal_kv_chart_m10
  BEAL_KLEIN_VERIFY_H_VAL beal_kv_e3
  (beal_kv_mk_mul (beal_kv_mk_pow beal_kv_m_tm 2) beal_kv_poly_hw);;
let BEAL_KLEIN_VERIFY_M10_E3_T = beal_kv_struct beal_kv_chart_m10
  BEAL_KLEIN_VERIFY_T9_VAL beal_kv_e3
  (beal_kv_mk_mul `&9:int`
    (beal_kv_mk_mul (beal_kv_mk_pow beal_kv_m_tm 6) beal_kv_poly_tw));;

(* chart m10, vector e1 *)

let BEAL_KLEIN_VERIFY_M10_E1_Q = beal_kv_struct beal_kv_chart_m10
  BEAL_KLEIN_VERIFY_Q_VAL beal_kv_e1 `q:int`;;
let BEAL_KLEIN_VERIFY_M10_E1_H = beal_kv_struct beal_kv_chart_m10
  BEAL_KLEIN_VERIFY_H_VAL beal_kv_e1
  (beal_kv_mk_mul (beal_kv_mk_pow beal_kv_m_tm 2) `h:int`);;
let BEAL_KLEIN_VERIFY_M10_E1_T = beal_kv_struct beal_kv_chart_m10
  BEAL_KLEIN_VERIFY_T9_VAL beal_kv_e1
  (beal_kv_mk_mul `&9:int`
    (beal_kv_mk_mul (beal_kv_mk_pow beal_kv_m_tm 6) `t:int`));;

(* chart m01, vector e1 *)

let BEAL_KLEIN_VERIFY_M01_E1_Q = beal_kv_struct beal_kv_chart_m01
  BEAL_KLEIN_VERIFY_Q_VAL beal_kv_e1 `q:int`;;
let BEAL_KLEIN_VERIFY_M01_E1_H = beal_kv_struct beal_kv_chart_m01
  BEAL_KLEIN_VERIFY_H_VAL beal_kv_e1
  (beal_kv_mk_mul (beal_kv_mk_pow `j:int` 2) `h:int`);;
let BEAL_KLEIN_VERIFY_M01_E1_T = beal_kv_struct beal_kv_chart_m01
  BEAL_KLEIN_VERIFY_T9_VAL beal_kv_e1
  (beal_kv_mk_mul `&9:int`
    (beal_kv_mk_mul (beal_kv_mk_pow `j:int` 6) `t:int`));;

(* reduction modulo m and D of the three polynomials *)

let BEAL_KLEIN_VERIFY_REDUCTION =
  let mk e x ee cc =
    mk_eq(beal_kv_mk_mul (beal_kv_mk_pow `&2 * q:int` e) x,
          mk_binop beal_kv_add_tm (beal_kv_mk_mul beal_kv_d_tm ee)
                                  (beal_kv_mk_mul beal_kv_m_tm cc)) in
  prove(list_mk_conj
   [mk 2 beal_kv_poly_kw beal_kv_poly_ke beal_kv_poly_kc;
    mk 3 beal_kv_poly_hw beal_kv_poly_he beal_kv_poly_hc;
    mk 8 beal_kv_poly_tw beal_kv_poly_te beal_kv_poly_tc],
   REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the good prime certificates.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VERIFY_PRIME_CANCEL = prove
 (`!p a x e. prime p /\ ~(&p divides a) /\ &p divides (a pow e * x)
             ==> &p divides x`,
  ASM_SMT_TAC[INT_COPRIME_DIVPROD; INT_COPRIME_RPOW; INT_PRIME_COPRIME_EQ;
    INT_PRIME]);;

(* chart m10 (m <> 0), vector e3 *)

let BEAL_KLEIN_VERIFY_GOOD_M10_E3 = prove
 (list_mk_forall([`q:int`;`h:int`;`t:int`;`j:int`;`p:num`],
   mk_imp(list_mk_conj
    [beal_kv_syz_tm;
     mk_neg(mk_eq(beal_kv_m_tm,`&0:int`));
     `prime p`; `5 <= p`; `~(p = 7)`;
     mk_binary "int_divides" (`&p:int`,beal_kv_m_tm);
     mk_binary "int_divides" (`&p:int`,beal_kv_d_tm);
     `~(&p divides (&2 * q:int))`;
     mk_disj(mk_neg(mk_binary "int_divides"
               (`(&p:int) pow 4`,beal_kv_mk_mul `&3:int` beal_kv_poly_kw)),
             mk_neg(mk_binary "int_divides"
               (`(&p:int) pow 6`,beal_kv_poly_hw)))],
    `beal_klein_elimination_certified (q,h,t,j)`)),
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  REWRITE_TAC[beal_klein_elimination_certified] THEN
  ASM_SIMP_TAC[CONJUNCT1 BEAL_KLEIN_VERIFY_SELECT] THEN
  DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `(&0:int,&0:int,&1:int)`] THEN
  MATCH_MP_TAC BEAL_KLEIN_VERIFY_GOOD_STRUCT THEN
  MAP_EVERY EXISTS_TAC [beal_kv_poly_kw; beal_kv_poly_hw; beal_kv_poly_tw] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_VERIFY_M10_E3_Q; BEAL_KLEIN_VERIFY_M10_E3_H;
               BEAL_KLEIN_VERIFY_M10_E3_T] THEN
  SUBGOAL_THEN
   (list_mk_conj (map (fun x -> mk_binary "int_divides" (`&p:int`,x))
     [beal_kv_poly_kw; beal_kv_poly_hw; beal_kv_poly_tw]))
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC BEAL_KLEIN_VERIFY_PRIME_CANCEL THEN
    EXISTS_TAC `&2 * q:int` THENL
     [EXISTS_TAC `2`; EXISTS_TAC `3`; EXISTS_TAC `8`] THEN
    ASM_REWRITE_TAC[BEAL_KLEIN_VERIFY_REDUCTION] THEN
    MATCH_MP_TAC INT_DIVIDES_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIVIDES_LMUL] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  CONV_TAC TAUT);;

(* vector e1, charts m10 and m01 *)

let BEAL_KLEIN_VERIFY_GOOD_M10_E1 = prove
 (list_mk_forall([`q:int`;`h:int`;`t:int`;`j:int`;`p:num`],
   mk_imp(list_mk_conj
    [beal_kv_syz_tm;
     mk_neg(mk_eq(beal_kv_m_tm,`&0:int`));
     `prime p`; `5 <= p`; `~(p = 7)`;
     `&p divides (&3 * q:int)`; `&p divides (h:int)`;
     `&p divides (&12 * t:int)`;
     `~(&p pow 4 divides (&3 * q:int)) \/ ~(&p pow 6 divides (h:int)) \/
      ~(&p pow 14 divides (&12 * t:int))`],
    `beal_klein_elimination_certified (q,h,t,j)`)),
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  REWRITE_TAC[beal_klein_elimination_certified] THEN
  ASM_SIMP_TAC[CONJUNCT1 BEAL_KLEIN_VERIFY_SELECT] THEN
  DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `(&1:int,&0:int,&0:int)`] THEN
  MATCH_MP_TAC BEAL_KLEIN_VERIFY_GOOD_STRUCT THEN
  MAP_EVERY EXISTS_TAC [`q:int`; `h:int`; `t:int`] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_VERIFY_M10_E1_Q; BEAL_KLEIN_VERIFY_M10_E1_H;
               BEAL_KLEIN_VERIFY_M10_E1_T]);;

let BEAL_KLEIN_VERIFY_GOOD_M01_E1 = prove
 (list_mk_forall([`q:int`;`h:int`;`t:int`;`j:int`;`p:num`],
   mk_imp(list_mk_conj
    [beal_kv_syz_tm;
     mk_eq(beal_kv_m_tm,`&0:int`); `~(j:int = &0)`;
     `prime p`; `5 <= p`; `~(p = 7)`;
     `&p divides (&3 * q:int)`; `&p divides (h:int)`;
     `&p divides (&12 * t:int)`;
     `~(&p pow 4 divides (&3 * q:int)) \/ ~(&p pow 6 divides (h:int)) \/
      ~(&p pow 14 divides (&12 * t:int))`],
    `beal_klein_elimination_certified (q,h,t,j)`)),
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  REWRITE_TAC[beal_klein_elimination_certified] THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 BEAL_KLEIN_VERIFY_SELECT)] THEN
  DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `(&1:int,&0:int,&0:int)`] THEN
  MATCH_MP_TAC BEAL_KLEIN_VERIFY_GOOD_STRUCT THEN
  MAP_EVERY EXISTS_TAC [`q:int`; `h:int`; `t:int`] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_VERIFY_M01_E1_Q; BEAL_KLEIN_VERIFY_M01_E1_H;
               BEAL_KLEIN_VERIFY_M01_E1_T]);;

(* any chart and vector, by the tests themselves *)

let BEAL_KLEIN_VERIFY_GOOD_GEN = prove
 (`!q h t j A d p z.
        beal_klein_elimination_select (q,h,t,j) = (A,d) /\
        ~(d = &0) /\ prime p /\ 5 <= p /\ ~(p = 7) /\
        beal_klein_elimination_test (A,d) z (&1) (&p) /\
        ~(beal_klein_elimination_test (A,d) z (&p) (&1))
        ==> beal_klein_elimination_certified (q,h,t,j)`,
  ASM_SMT_TAC[beal_klein_elimination_certified; beal_klein_elimination_good]);;

(* The same with the parts of the syzygy and of K that depend on q and h     *)
(* only as separate hypotheses (they are proved once for each pair (q,h)),   *)
(* and the refutation by K only: K = (--(3 q) t + k1) t + k0.                *)

let beal_kv_rhs_parts =
  (* rhs = r0 + (r1 - (r2 + t) * t) * t *)
  let r0 = lhand beal_kv_rhs_tm in
  let s = lhand(rand beal_kv_rhs_tm) in
  let r1 = lhand s in
  let r2 = lhand(lhand(rand s)) in
  [r0; r1; r2];;

let beal_kv_k_parts =
  [`&3 * (h:int) pow 3 + &24 * q pow 3 * h`;
   `&237 * (q:int) pow 2 * h pow 4 + &1908 * q pow 5 * h pow 2 +
    &3888 * q pow 8`];;

let BEAL_KLEIN_VERIFY_GOOD_M10_E3_K = prove
 (list_mk_forall([`q:int`;`h:int`;`t:int`;`j:int`;`p:num`;`e:num`;
                  `r0:int`;`r1:int`;`r2:int`;`k1:int`;`k0:int`;`dd:int`;
                  `mm:int`],
   mk_imp(list_mk_conj
    [mk_eq(el 0 beal_kv_rhs_parts,`r0:int`);
     mk_eq(el 1 beal_kv_rhs_parts,`r1:int`);
     mk_eq(el 2 beal_kv_rhs_parts,`r2:int`);
     mk_eq(el 0 beal_kv_k_parts,`k1:int`);
     mk_eq(el 1 beal_kv_k_parts,`k0:int`);
     mk_eq(beal_kv_d_tm,`dd:int`);
     `(j:int) pow 2 = r0 + (r1 - (r2 + t) * t) * t`;
     mk_eq(beal_kv_m_tm,`mm:int`);
     `~(mm:int = &0)`;
     `prime p`; `5 <= p`; `~(p = 7)`;
     `&p divides (mm:int)`; `&p divides (dd:int)`;
     `~(&p divides (&2 * q:int))`;
     `e <= 4`;
     `~((&p:int) pow e divides &3 * ((--(&3 * q) * t + k1) * t + k0))`],
    `beal_klein_elimination_certified (q,h,t,j)`)),
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(SYM(CONJUNCT1 th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(SYM(CONJUNCT1 th))) THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_KLEIN_VERIFY_GOOD_M10_E3 THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && free_in `e:num` (concl th))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `x:int = y /\ a divides b ==> b divides x ==> a divides y`) THEN
  CONJ_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
  MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_REWRITE_TAC[]);;
