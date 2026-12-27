(* ========================================================================= *)
(* Leading coefficients of univariate polynomials up to a degree bound.      *)
(*                                                                           *)
(* poly_lead f n p a means that p has degree <= n and coefficient a of x^n.  *)
(* This is preserved by sums (same n), products (adding the n's) and powers, *)
(* so the top coefficient of a homogeneous expression in polynomials is the  *)
(* same expression in their top coefficients. POLY_LEAD_TAC automates this.  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "Elliptic/algebra.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_polytop_iface = !the_interface;;
let ellport_polytop_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let poly_lead = new_definition
 `poly_lead (f:A ring) n (p:(1->num)->A) a <=>
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= n /\
        coeff n p = a`;;

let COEFF_GT_DEG = prove
 (`!(f:A ring) p d.
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p < d
        ==> coeff d p = ring_0 f`,
  REWRITE_TAC[IN_POLY_RING_UNIV; GSYM NOT_LE] THEN
  MESON_TAC[COEFF_NONZERO_LE_DEG]);;

let POLY_LEAD_IN_CARRIER = prove
 (`!(f:A ring) n p a. poly_lead f n p a ==> a IN ring_carrier f`,
  REWRITE_TAC[poly_lead; IN_POLY_RING_UNIV; RING_POLYNOMIAL_COEFF] THEN
  MESON_TAC[]);;

let POLY_LEAD_EXISTS = prove
 (`!(f:A ring) n p.
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= n
        ==> poly_lead f n p (coeff n p)`,
  SIMP_TAC[poly_lead]);;

let POLY_LEAD_DEG = prove
 (`!(f:A ring) n p a.
        poly_lead f n p a /\ ~(a = ring_0 f) ==> poly_deg f p = n`,
  ASM_SMT_TAC[poly_lead; IN_POLY_RING_UNIV; COEFF_NONZERO_LE_DEG]);;

let POLY_LEAD_0 = prove
 (`!(f:A ring) n. poly_lead f n (ring_0(poly_ring f (:1))) (ring_0 f)`,
  REWRITE_TAC[poly_lead; RING_0; POLY_RING_CLAUSES; POLY_DEG_0; COEFF_POLY_0;
    LE_0]);;

let POLY_LEAD_CONST = prove
 (`!(f:A ring) c. c IN ring_carrier f ==> poly_lead f 0 (poly_const f c) c`,
  SIMP_TAC[poly_lead; POLY_CONST; POLY_DEG_CONST; LE_REFL; COEFF_POLY_CONST]);;

let POLY_LEAD_1 = prove
 (`!(f:A ring). poly_lead f 0 (ring_1(poly_ring f (:1))) (ring_1 f)`,
  REWRITE_TAC[poly_lead; RING_1; POLY_RING_CLAUSES; POLY_DEG_1; COEFF_POLY_1;
    LE_REFL]);;

let POLY_LEAD_OF_NUM = prove
 (`!(f:A ring) k.
        poly_lead f 0 (ring_of_num(poly_ring f (:1)) k) (ring_of_num f k)`,
  ASM_SIMP_TAC[RING_OF_NUM_POLY_RING; POLY_LEAD_CONST; RING_OF_NUM]);;

let POLY_LEAD_VAR = prove
 (`!(f:A ring). poly_lead f 1 (poly_var f one) (ring_1 f)`,
  REWRITE_TAC[poly_lead; POLY_VAR; IN_UNIV; POLY_DEG_VAR; COEFF_POLY_VAR] THEN
  ARITH_TAC);;

let POLY_LEAD_NEG = prove
 (`!(f:A ring) n p a.
        poly_lead f n p a
        ==> poly_lead f n (ring_neg(poly_ring f (:1)) p) (ring_neg f a)`,
  ASM_SMT_TAC[poly_lead; RING_NEG; POLY_RING_CLAUSES; COEFF_POLY_NEG;
    POLY_DEG_NEG; IN_POLY_RING_UNIV]);;

let POLY_LEAD_ADD = prove
 (`!(f:A ring) n p q a b.
        poly_lead f n p a /\ poly_lead f n q b
        ==> poly_lead f n (ring_add(poly_ring f (:1)) p q) (ring_add f a b)`,
  ASM_SMT_TAC[poly_lead; POLY_RING_CLAUSES; COEFF_POLY_ADD;
    POLY_DEG_ADD_LE_GEN; IN_POLY_RING_UNIV]);;

let POLY_LEAD_SUB = prove
 (`!(f:A ring) n p q a b.
        poly_lead f n p a /\ poly_lead f n q b
        ==> poly_lead f n (ring_sub(poly_ring f (:1)) p q) (ring_sub f a b)`,
  ASM_SMT_TAC[ring_sub; POLY_LEAD_ADD; POLY_LEAD_NEG]);;

let POLY_LEAD_MUL = prove
 (`!(f:A ring) m n p q a b.
        poly_lead f m p a /\ poly_lead f n q b
        ==> poly_lead f (m + n) (ring_mul(poly_ring f (:1)) p q)
                       (ring_mul f a b)`,
  ASM_SMT_TAC[poly_lead; IN_POLY_RING_UNIV; POLY_RING_CLAUSES;
    RING_POLYNOMIAL_MUL; COEFF_POLY_MUL_LE; POLY_DEG_MUL_LE]);;

let POLY_LEAD_POW = prove
 (`!(f:A ring) k m p a.
        poly_lead f m p a
        ==> poly_lead f (k * m) (ring_pow(poly_ring f (:1)) p k)
                       (ring_pow f a k)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ring_pow; MULT_CLAUSES; POLY_LEAD_1;
    POLY_LEAD_MUL]);;

let POLY_LEAD_LT = prove
 (`!(f:A ring) m n p a.
        poly_lead f m p a /\ m < n ==> poly_lead f n p (ring_0 f)`,
  ASM_SMT_TAC[poly_lead; COEFF_GT_DEG]);;

let POLY_LEAD_EQ = prove
 (`!(f:A ring) m n p a b.
        poly_lead f m p a /\ m = n /\ a = b ==> poly_lead f n p b`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Automation. POLY_LEAD_RULE ths tm proves poly_lead f n tm a for a ring    *)
(* expression tm in poly_ring f (:1), built from atoms with poly_lead facts  *)
(* in ths, constants poly_const f c and numerals. Each constant c leaves an  *)
(* assumption c IN ring_carrier f. Summands must have provably equal degree. *)
(* POLY_LEAD_TAC proves goals poly_lead f n tm a using the poly_lead         *)
(* assumptions as atoms, with the degree checked by ARITH_TAC and the value  *)
(* by RING_TAC.                                                              *)
(* ------------------------------------------------------------------------- *)

let POLY_LEAD_RULE =
  let dest_poly_lead tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("poly_lead",_),f),n),p),a) -> f,n,p,a
    | _ -> failwith "dest_poly_lead" in
  let degree th = let _,n,_,_ = dest_poly_lead(concl th) in n
  and poly th = let _,_,p,_ = dest_poly_lead(concl th) in p in
  let fix_degree n th =
    let m = degree th in
    if m = n then th else
    let eq = ARITH_RULE(mk_eq(m,n)) in
    CONV_RULE(RATOR_CONV(RATOR_CONV(RAND_CONV(K eq)))) th in
  fun atoms ->
    let rec rule tm =
      try find (fun th -> poly th = tm) atoms with Failure _ ->
      match tm with
        Comb(Comb(Comb(Const("ring_add",_),_),x),y) -> binop POLY_LEAD_ADD x y
      | Comb(Comb(Comb(Const("ring_sub",_),_),x),y) -> binop POLY_LEAD_SUB x y
      | Comb(Comb(Comb(Const("ring_mul",_),_),x),y) ->
          MATCH_MP POLY_LEAD_MUL (CONJ (rule x) (rule y))
      | Comb(Comb(Const("ring_neg",_),_),x) -> MATCH_MP POLY_LEAD_NEG (rule x)
      | Comb(Comb(Comb(Const("ring_pow",_),r),x),k) ->
          MATCH_MP (SPEC k (ISPEC (rand(rator r)) POLY_LEAD_POW)) (rule x)
      | Comb(Comb(Const("poly_const",_),f),c) ->
          MP (ISPECL [f;c] POLY_LEAD_CONST)
             (ASSUME(mk_comb(mk_comb(mk_const("IN",[type_of c,aty]),c),
                             mk_comb(mk_const("ring_carrier",
                                              [type_of c,aty]),f))))
      | Comb(Comb(Const("ring_of_num",_),r),k) ->
          let f = rand(rator r) in ISPECL [f;k] POLY_LEAD_OF_NUM
      | Comb(Const("ring_1",_),r) -> ISPEC (rand(rator r)) POLY_LEAD_1
      | Comb(Comb(Const("poly_var",_),f),_) -> ISPEC f POLY_LEAD_VAR
      | _ -> failwith "POLY_LEAD_RULE: unknown subterm"
    and binop pth x y =
      let thx = rule x and thy = rule y in
      MATCH_MP pth (CONJ thx (fix_degree (degree thx) thy)) in
    rule;;

let POLY_LEAD_TAC : tactic =
  let is_poly_lead tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("poly_lead",_),_),_),_),_) -> true
    | _ -> false in
  fun (asl,w as g) ->
    let atoms = filter (is_poly_lead o concl) (map snd asl) in
    let th = POLY_LEAD_RULE atoms (rand(rator w)) in
    let n = rand(rator(rator(concl th))) and a = rand(concl th) in
    let th' =
      itlist DISCH (filter (fun h -> not(is_poly_lead h)) (hyp th)) th in
    (MATCH_MP_TAC POLY_LEAD_EQ THEN MAP_EVERY EXISTS_TAC [n;a] THEN
     REPEAT CONJ_TAC THENL
      [MP_TAC th' THEN ASM_SIMP_TAC[];
       ARITH_TAC;
       REFL_TAC ORELSE RING_TAC]) g;;

(* ------------------------------------------------------------------------- *)
(* Finite fields: x^q = x and q a power of the characteristic in the form    *)
(* used here (cf. FINITE_FIELD_ELEMENT_POW and FINITE_FIELD_CARD_CHAR_POWER  *)
(* in Library/finite_fields.ml), and x^q - x as the product of all x - c.    *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_POW_CARD = prove
 (`!(f:A ring) x.
        field f /\ FINITE(ring_carrier f) /\ x IN ring_carrier f
        ==> ring_pow f x (CARD(ring_carrier f)) = x`,
  SIMP_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD; FIELD_IMP_INTEGRAL_DOMAIN]);;

let FINITE_FIELD_CARD_CHAR_POW = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> prime(ring_char f) /\
            ?n. ~(n = 0) /\ CARD(ring_carrier f) = ring_char f EXP n`,
  SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN;
           FINITE_FIELD_CARD_CHAR_POWER]);;

let POLY_LEAD_X_MINUS = prove
 (`!(f:A ring) c.
        c IN ring_carrier f
        ==> poly_lead f 1
             (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c))
             (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 f:A = ring_sub f (ring_1 f) (ring_0 f)` SUBST1_TAC THENL
   [SIMP_TAC[RING_SUB_RZERO; RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_SUB THEN REWRITE_TAC[POLY_LEAD_VAR] THEN
  MATCH_MP_TAC POLY_LEAD_LT THEN MAP_EVERY EXISTS_TAC [`0`; `c:A`] THEN
  ASM_SIMP_TAC[POLY_LEAD_CONST; ARITH]);;

let POLY_LEAD_PRODUCT_X_MINUS = prove
 (`!(f:A ring) s.
        FINITE s /\ s SUBSET ring_carrier f
        ==> poly_lead f (CARD s)
             (ring_product (poly_ring f (:1)) s
               (\c. ring_sub (poly_ring f (:1)) (poly_var f one)
                             (poly_const f c)))
             (ring_1 f)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; POLY_LEAD_1; INSERT_SUBSET] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f (x:A)) IN
    ring_carrier (poly_ring f (:1))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_1; POLY_LEAD_MUL; POLY_LEAD_X_MINUS]);;

let FINITE_FIELD_PRODUCT_X_MINUS = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ring_product (poly_ring f (:1)) (ring_carrier f)
              (\c. ring_sub (poly_ring f (:1)) (poly_var f one)
                            (poly_const f c)) =
            ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
                        (CARD(ring_carrier f)))
              (poly_var f one)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:A ring`; `1`] X_POW_SUB_X_FINITE_FIELD) THEN
  ASM_REWRITE_TAC[ARITH_EQ; EXP_1] THEN STRIP_TAC THEN
  MATCH_MP_TAC MONIC_POLY_EQ_ROOTS_PRODUCT THEN
  ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_EVAL_SUB; POLY_EVAL_POW;
    POLY_EVAL_VAR; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW;
    FINITE_FIELD_ELEMENT_POW; RING_SUB_REFL]);;

let FINITE_FIELD_PRODUCT_SUB = prove
 (`!(f:A ring) (s:B ring) h x.
        field f /\ FINITE(ring_carrier f) /\ ring_homomorphism(f,s) h /\
        x IN ring_carrier s
        ==> ring_product s (ring_carrier f) (\c. ring_sub s x (h c)) =
            ring_sub s (ring_pow s x (CARD(ring_carrier f))) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_FIELD_PRODUCT_X_MINUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `poly_extend (f,s) (h:A->B) (\v:1. x)`) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_PRODUCT th;
                 RING_POW; RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]) THEN
  ASM_SMT_TAC[POLY_EXTEND_VAR; RING_PRODUCT_EQ; o_THM; RING_HOMOMORPHISM_SUB;
    POLY_CONST; POLY_EXTEND_CONST; POLY_VAR]);;
let POLY_LEAD_PAIR_NONZERO = prove
 (`!(f:A ring) x z.
        x IN ring_carrier(poly_ring f (:1)) /\
        z IN ring_carrier(poly_ring f (:1)) /\
        ~(x = ring_0(poly_ring f (:1)) /\ z = ring_0(poly_ring f (:1)))
        ==> ~(coeff (MAX (poly_deg f x) (poly_deg f z)) x = ring_0 f /\
              coeff (MAX (poly_deg f x) (poly_deg f z)) z = ring_0 f)`,
  ASM_SMT_TAC[POLY_RING_CLAUSES; POLY_DEG_0; POLY_TOP_NONZERO]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_polytop_iface;;
type_invention_error := ellport_polytop_tie;;
