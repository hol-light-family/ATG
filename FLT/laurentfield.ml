(* ========================================================================= *)
(* Laurent series k((t)) = Frac(k[[t]]) over a field k: the embedding of     *)
(* k[[t]], the variable t and coefficients for integer exponents, with their *)
(* algebra (LAURENT_ lemmas, LRF_ helpers).                                  *)
(*                                                                           *)
(* The file needs only Library/ringtheory.ml.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 48 theorems of this file are kept.  *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Fractions in the fraction ring of an integral domain.                     *)
(* ------------------------------------------------------------------------- *)

let FRACTION_RING_FRACTION = prove
 (`!(r:A ring) z.
        integral_domain r /\ z IN ring_carrier(fraction_ring r)
        ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                  ~(b = ring_0 r) /\
                  ring_mul (fraction_ring r) z
                    (ring_fractionate r {x | ring_regular r x} b) =
                  ring_fractionate r {x | ring_regular r x} a`,
  ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; field_of_fractions;
    RING_MUL_SYM; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Laurent series k((t)) as the fraction field of k[[t]], the variable t     *)
(* and coefficients (for integer exponents).                                 *)
(* ------------------------------------------------------------------------- *)

let laurent_field = define
 `laurent_field (k:A ring) = fraction_ring(powser_ring k (:1))`;;

let laurent_embed = define
 `laurent_embed (k:A ring) =
        ring_fractionate (powser_ring k (:1))
                         {s | ring_regular (powser_ring k (:1)) s}`;;

let laurent_t = define
 `laurent_t (k:A ring) = laurent_embed k (poly_var k one)`;;

let laurent_coeff = define
 `laurent_coeff (k:A ring) (i:int) z =
        @c. ?s m. s IN ring_carrier(powser_ring k (:1)) /\
                  z = ring_div (laurent_field k) (laurent_embed k s)
                        (ring_pow (laurent_field k) (laurent_t k) m) /\
                  c = if &0 <= i + &m then coeff (num_of_int(i + &m)) s
                      else ring_0 k`;;

(* ------------------------------------------------------------------------- *)
(* Laurent series: coefficients.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Power series over k and the Laurent field.                                *)
(* ------------------------------------------------------------------------- *)

let LRF_BASICS = prove
 (`!k:A ring.
        field k
        ==> integral_domain(powser_ring k (:1)) /\
            field(laurent_field k) /\
            ring_monomorphism(powser_ring k (:1),laurent_field k)
                             (laurent_embed k) /\
            poly_var k one IN ring_carrier(powser_ring k (:1)) /\
            ~(poly_var k one = poly_0 k) /\
            laurent_t k IN ring_carrier(laurent_field k) /\
            ~(laurent_t k = ring_0(laurent_field k))`,
  ASM_SMT_TAC[laurent_field; FRACTION_FIELD; laurent_t;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER;
    RING_MONOMORPHISM_EQ_0; POWSER_RING_CLAUSES; POWSER_VAR_UNIV; FUN_EQ_COEFF;
    COEFF_POLY_VAR; COEFF_POLY_0; FIELD_NONTRIVIAL; laurent_embed;
    RING_MONOMORPHISM_FRACTIONATE; INTEGRAL_DOMAIN_POWSER_RING;
    FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* Embedding, powers of t, field identities, factorization t^m u.            *)
(* ------------------------------------------------------------------------- *)

let LRF_POWSER_CLOSED = prove
 (`!k:A ring.
        poly_0 k IN ring_carrier(powser_ring k (:1)) /\
        poly_1 k IN ring_carrier(powser_ring k (:1)) /\
        (!s. s IN ring_carrier(powser_ring k (:1))
             ==> poly_neg k s IN ring_carrier(powser_ring k (:1))) /\
        (!s s'. s IN ring_carrier(powser_ring k (:1)) /\
                s' IN ring_carrier(powser_ring k (:1))
                ==> poly_add k s s' IN ring_carrier(powser_ring k (:1)) /\
                    poly_mul k s s' IN ring_carrier(powser_ring k (:1))) /\
        (!m. poly_pow k (poly_var k one) m IN
             ring_carrier(powser_ring k (:1)))`,
  ASM_SIMP_TAC[POWSER_CLAUSES; RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
    RING_POW; POWSER_VAR_UNIV]);;

let LRF_EMBED = prove
 (`!k:A ring.
        field k
        ==> (!s. s IN ring_carrier(powser_ring k (:1))
                 ==> laurent_embed k s IN ring_carrier(laurent_field k)) /\
            laurent_embed k (poly_0 k) = ring_0(laurent_field k) /\
            laurent_embed k (poly_1 k) = ring_1(laurent_field k) /\
            (!s. s IN ring_carrier(powser_ring k (:1))
                 ==> laurent_embed k (poly_neg k s) =
                     ring_neg (laurent_field k) (laurent_embed k s)) /\
            (!s s'. s IN ring_carrier(powser_ring k (:1)) /\
                    s' IN ring_carrier(powser_ring k (:1))
                    ==> laurent_embed k (poly_add k s s') =
                        ring_add (laurent_field k) (laurent_embed k s)
                                 (laurent_embed k s')) /\
            (!s s'. s IN ring_carrier(powser_ring k (:1)) /\
                    s' IN ring_carrier(powser_ring k (:1))
                    ==> laurent_embed k (poly_mul k s s') =
                        ring_mul (laurent_field k) (laurent_embed k s)
                                 (laurent_embed k s')) /\
            (!m. laurent_embed k (poly_pow k (poly_var k one) m) =
                 ring_pow (laurent_field k) (laurent_t k) m)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRF_BASICS) THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (k:A ring) (:1),laurent_field k)
                     (laurent_embed k)`
  (LABEL_TAC "hom") THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_SMT_TAC[POWSER_CLAUSES; laurent_t; RING_HOMOMORPHISM_0;
    RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let LRF_T_POW = prove
 (`!(k:A ring) m.
        field k
        ==> ring_pow (laurent_field k) (laurent_t k) m IN
            ring_carrier(laurent_field k) /\
            ~(ring_pow (laurent_field k) (laurent_t k) m =
              ring_0(laurent_field k))`,
  ASM_SMT_TAC[LRF_BASICS; RING_POW; FIELD_POW_EQ_0]);;

let LRF_DIV_ADD = prove
 (`!f:B ring a b c.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_add f (ring_div f a c) (ring_div f b c) =
            ring_div f (ring_add f a b) c`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_DIV_NEG = prove
 (`!f:B ring a c.
        field f /\ a IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_neg f (ring_div f a c) = ring_div f (ring_neg f a) c`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_DIV_MUL = prove
 (`!f:B ring a b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(c = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_mul f (ring_div f a c) (ring_div f b d) =
            ring_div f (ring_mul f a b) (ring_mul f c d)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LRF_RING_CANCEL = prove
 (`!r:B ring z t u v a.
        z IN ring_carrier r /\ t IN ring_carrier r /\ u IN ring_carrier r /\
        v IN ring_carrier r /\ a IN ring_carrier r /\
        ring_mul r z (ring_mul r t u) = a /\ ring_mul r u v = ring_1 r
        ==> ring_mul r z t = ring_mul r a v`,
  RING_TAC);;

let LRF_POWSER_FACTOR = prove
 (`!(k:A ring) s.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\ ~(s = poly_0 k)
        ==> ?m u. u IN ring_carrier(powser_ring k (:1)) /\
                  ring_unit (powser_ring k (:1)) u /\
                  s = poly_mul k (poly_pow k (poly_var k one) m) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?d. ~(coeff d (s:(1->num)->A) = ring_0 k)` MP_TAC THENL
   [UNDISCH_TAC `~(s:(1->num)->A = poly_0 k)` THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0; NOT_FORALL_THM];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min" o REWRITE_RULE[]))) THEN
  EXISTS_TAC `d:num` THEN
  ABBREV_TAC `u = \mon:1->num. coeff (mon one + d) (s:(1->num)->A)` THEN
  SUBGOAL_THEN `!j. coeff j (u:(1->num)->A) = coeff (j + d) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  EXISTS_TAC `u:(1->num)->A` THEN ASM_SMT_TAC[RING_UNIT_POWSER_RING; COEFF_0;
    FIELD_UNIT; IN_POWSER_RING_CARRIER_COEFF; FUN_EQ_COEFF;
    RING_POWERSERIES_COEFF; COEFF_POLY_VARPOW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The representation s / t^m.                                               *)
(* ------------------------------------------------------------------------- *)

let LRF_SETUP_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `field(k:A ring)` then
      STRIP_ASSUME_TAC(MATCH_MP LRF_EMBED th) THEN
      STRIP_ASSUME_TAC(MATCH_MP LRF_BASICS th)
    else NO_TAC);;

let LAURENT_FIELD = prove
 (`!k:A ring.
        field k
        ==> field(laurent_field k) /\
            ring_monomorphism(powser_ring k (:1),laurent_field k)
                             (laurent_embed k)`,
  SIMP_TAC[LRF_BASICS]);;

let LAURENT_REP = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> ?s m. s IN ring_carrier(powser_ring k (:1)) /\
                  z = ring_div (laurent_field k) (laurent_embed k s)
                        (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
         FRACTION_RING_FRACTION) THEN
  ASM_REWRITE_TAC[GSYM laurent_field; GSYM laurent_embed;
    CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:(1->num)->A`] LRF_POWSER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `u:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `v = ring_inv (powser_ring k (:1)) (u:(1->num)->A)` THEN
  SUBGOAL_THEN
   `(v:(1->num)->A) IN ring_carrier(powser_ring k (:1)) /\
    poly_mul k u v = poly_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[POWSER_CLAUSES; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`poly_mul k a (v:(1->num)->A)`; `m:num`] THEN
  ASM_SIMP_TAC[LRF_POWSER_CLOSED] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(prove
   (`!f x y z:B.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f) /\ ring_mul f z y = x
        ==> ring_div f x y = z`,
    REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
  ASM_SMT_TAC[LRF_T_POW; LRF_RING_CANCEL; LRF_POWSER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let LRF_COEFF_SHIFT = prove
 (`!(k:A ring) s n j.
        s IN ring_carrier(powser_ring k (:1))
        ==> (if &0 <= j
             then coeff (num_of_int j)
                        (poly_mul k s (poly_pow k (poly_var k one) n))
             else ring_0 k) =
            (if &0 <= j - &n then coeff (num_of_int(j - &n)) s
             else ring_0 k)`,
  ASM_SMT_TAC[IN_POWSER_RING_CARRIER_COEFF; RING_POWERSERIES_COEFF;
    COEFF_POLY_MUL_VARPOW]);;

let LRF_COEFF_EQ_REP = prove
 (`!(k:A ring) s s' m m'.
        s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> ((!i. (if &0 <= i + &m then coeff (num_of_int(i + &m)) s
                   else ring_0 k) =
                  (if &0 <= i + &m' then coeff (num_of_int(i + &m')) s'
                   else ring_0 k)) <=>
             poly_mul k s (poly_pow k (poly_var k one) m') =
             poly_mul k s' (poly_pow k (poly_var k one) m))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
    X_GEN_TAC `d:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `m':num`; `&d:int`]
      LRF_COEFF_SHIFT) THEN
    MP_TAC(ISPECL [`k:A ring`; `s':(1->num)->A`; `m:num`; `&d:int`]
      LRF_COEFF_SHIFT) THEN
    ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&d - &m' - &m:int`) THEN
    REWRITE_TAC[INT_ARITH `(d - m' - m) + m:int = d - m'`;
                INT_ARITH `(d - m' - m) + m':int = d - m`];
    DISCH_TAC THEN X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(1->num)->A`; `m':num`;
                   `i + &m + &m':int`] LRF_COEFF_SHIFT) THEN
    ASM_SMT_TAC[LRF_COEFF_SHIFT]]);;

let LRF_DIV_EQ = prove
 (`!(k:A ring) s s' m m'.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> (ring_div (laurent_field k) (laurent_embed k s)
               (ring_pow (laurent_field k) (laurent_t k) m) =
             ring_div (laurent_field k) (laurent_embed k s')
               (ring_pow (laurent_field k) (laurent_t k) m') <=>
             poly_mul k s (poly_pow k (poly_var k one) m') =
             poly_mul k s' (poly_pow k (poly_var k one) m))`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  ASM_SIMP_TAC[LRF_T_POW; prove
   (`!f x y x' y':B.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ~(y = ring_0 f) /\ ~(y' = ring_0 f)
        ==> (ring_div f x y = ring_div f x' y' <=>
             ring_mul f x y' = ring_mul f x' y)`,
    REPEAT STRIP_TAC THEN FIELD_TAC)] THEN
  ASM_SMT_TAC[LRF_POWSER_CLOSED; RING_MONOMORPHISM_INJECTIVE_EQ]);;

let LAURENT_COEFF_REP = prove
 (`!(k:A ring) s m i.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> laurent_coeff k i
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            if &0 <= i + &m then coeff (num_of_int(i + &m)) s else ring_0 k`,
  ASM_SMT_TAC[laurent_coeff; LRF_DIV_EQ; LRF_COEFF_EQ_REP]);;

let LAURENT_COEFF_EMBED = prove
 (`!(k:A ring) s i.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> laurent_coeff k i (laurent_embed k s) =
            if &0 <= i then coeff (num_of_int i) s else ring_0 k`,
  ASM_SMT_TAC[LAURENT_COEFF_REP; ring_pow; RING_DIV_1; LRF_EMBED]);;

let LAURENT_COEFF_IN_CARRIER = prove
 (`!(k:A ring) z i.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i z IN ring_carrier k`,
  ASM_SMT_TAC[LAURENT_REP; LAURENT_COEFF_REP; RING_0;
    IN_POWSER_RING_CARRIER_COEFF]);;

let LAURENT_COEFF_EQ = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z = laurent_coeff k i w)
        ==> z = w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  MP_TAC(SPEC_ALL LAURENT_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':(1->num)->A` (X_CHOOSE_THEN `m':num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A` (X_CHOOSE_THEN `m:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  REMOVE_THEN "c" MP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; LRF_COEFF_EQ_REP; LRF_DIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Common denominators and the ring operations on representations.           *)
(* ------------------------------------------------------------------------- *)

let LRF_RING_POW_SHIFT = prove
 (`!r:B ring s x m p.
        s IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r s (ring_pow r x (m + p)) =
            ring_mul r (ring_mul r s (ring_pow r x p)) (ring_pow r x m)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B`; `m:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B`; `p:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_pow r (x:B) m`,`a:B`) THEN
  SPEC_TAC(`ring_pow r (x:B) p`,`b:B`) THEN
  RING_TAC);;

let LRF_REP_SHIFT = prove
 (`!(k:A ring) s m p.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> ring_div (laurent_field k) (laurent_embed k s)
              (ring_pow (laurent_field k) (laurent_t k) m) =
            ring_div (laurent_field k)
              (laurent_embed k
                 (poly_mul k s (poly_pow k (poly_var k one) p)))
              (ring_pow (laurent_field k) (laurent_t k) (m + p))`,
  ASM_SIMP_TAC[LRF_DIV_EQ; LRF_POWSER_CLOSED; POWSER_CLAUSES;
    LRF_RING_POW_SHIFT; POWSER_VAR_UNIV]);;

let LRF_REP_COMMON = prove
 (`!(k:A ring) z w n.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k)
        ==> ?s s' m. s IN ring_carrier(powser_ring k (:1)) /\
                     s' IN ring_carrier(powser_ring k (:1)) /\
                     n <= m /\
                     z = ring_div (laurent_field k) (laurent_embed k s)
                           (ring_pow (laurent_field k) (laurent_t k) m) /\
                     w = ring_div (laurent_field k) (laurent_embed k s')
                           (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LAURENT_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->A` (X_CHOOSE_THEN `m2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:(1->num)->A` (X_CHOOSE_THEN `m1:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`poly_mul k s1 (poly_pow k (poly_var k one) (m2 + n)):(1->num)->A`;
    `poly_mul k s2 (poly_pow k (poly_var k one) (m1 + n)):(1->num)->A`;
    `m1 + m2 + n:num`] THEN
  ASM_SIMP_TAC[LRF_POWSER_CLOSED; ARITH_RULE `n <= m1 + m2 + n:num`] THEN
  ASM_SMT_TAC[LRF_REP_SHIFT]);;

let LRF_REP_ADD = prove
 (`!(k:A ring) s s' m.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> ring_add (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m))
              (ring_div (laurent_field k) (laurent_embed k s')
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k) (laurent_embed k (poly_add k s s'))
              (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  ASM_SMT_TAC[LRF_DIV_ADD; LRF_T_POW]);;

let LRF_REP_NEG = prove
 (`!(k:A ring) s m.
        field k /\ s IN ring_carrier(powser_ring k (:1))
        ==> ring_neg (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k) (laurent_embed k (poly_neg k s))
              (ring_pow (laurent_field k) (laurent_t k) m)`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN
  ASM_SMT_TAC[LRF_DIV_NEG; LRF_T_POW]);;

let LRF_REP_MUL = prove
 (`!(k:A ring) s s' m m'.
        field k /\ s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> ring_mul (laurent_field k)
              (ring_div (laurent_field k) (laurent_embed k s)
                 (ring_pow (laurent_field k) (laurent_t k) m))
              (ring_div (laurent_field k) (laurent_embed k s')
                 (ring_pow (laurent_field k) (laurent_t k) m')) =
            ring_div (laurent_field k) (laurent_embed k (poly_mul k s s'))
              (ring_pow (laurent_field k) (laurent_t k) (m + m'))`,
  REPEAT STRIP_TAC THEN LRF_SETUP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC LRF_DIV_MUL THEN ASM_SIMP_TAC[LRF_T_POW]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of sums and negatives.                                       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_ADD = prove
 (`!(k:A ring) z w i.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_add (laurent_field k) z w) =
            ring_add k (laurent_coeff k i z) (laurent_coeff k i w)`,
  ASM_SMT_TAC[LRF_REP_COMMON; LRF_REP_ADD;
    LAURENT_COEFF_REP; LRF_POWSER_CLOSED; COEFF_POLY_ADD; RING_ADD_LZERO;
    RING_0]);;

let LAURENT_COEFF_NEG = prove
 (`!(k:A ring) z i.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_neg (laurent_field k) z) =
            ring_neg k (laurent_coeff k i z)`,
  ASM_SMT_TAC[LAURENT_REP; LRF_REP_NEG; LAURENT_COEFF_REP;
    LRF_POWSER_CLOSED; COEFF_POLY_NEG; RING_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of products.                                                 *)
(* ------------------------------------------------------------------------- *)

let LRF_COEFF_MUL_REP = prove
 (`!(k:A ring) s s' m i.
        s IN ring_carrier(powser_ring k (:1)) /\
        s' IN ring_carrier(powser_ring k (:1))
        ==> (if &0 <= i + &(m + m)
             then coeff (num_of_int(i + &(m + m))) (poly_mul k s s')
             else ring_0 k) =
            ring_sum k {j | --(&m) <= j /\ j <= i + &m}
              (\j. ring_mul k
                    (if &0 <= j + &m then coeff (num_of_int(j + &m)) s
                     else ring_0 k)
                    (if &0 <= (i - j) + &m
                     then coeff (num_of_int((i - j) + &m)) s'
                     else ring_0 k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  ASM_CASES_TAC `&0 <= i + &m + &m:int` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o
      GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; COEFF_POLY_MUL] THEN
    SUBGOAL_THEN
     `{j:int | --(&m) <= j /\ j <= i + &m} = IMAGE (\a. &a - &m:int) (0..N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:int` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `num_of_int(j + &m)` THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_ARITH `x - m:int = y - m <=> x = y`; INT_OF_NUM_EQ] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; o_THM] THEN ASM_SMT_TAC[];
    SUBGOAL_THEN `{j:int | --(&m) <= j /\ j <= i + &m} = {}` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[RING_SUM_CLAUSES]]]);;

let LAURENT_COEFF_MUL = prove
 (`!(k:A ring) z w n i.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        (!j. j < --(&n) ==> laurent_coeff k j z = ring_0 k) /\
        (!j. j < --(&n) ==> laurent_coeff k j w = ring_0 k)
        ==> laurent_coeff k i (ring_mul (laurent_field k) z w) =
            ring_sum k {j | --(&n) <= j /\ j <= i + &n}
              (\j. ring_mul k (laurent_coeff k j z)
                              (laurent_coeff k (i - j) w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "z")
      (LABEL_TAC "w"))))) THEN
  MP_TAC(SPEC_ALL LRF_REP_COMMON) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) {j | --(&m) <= j /\ j <= i + &m}
      (\j. ring_mul k (laurent_coeff k j z) (laurent_coeff k (i - j) w))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LRF_REP_MUL; LAURENT_COEFF_REP; LRF_POWSER_CLOSED;
      LRF_COEFF_MUL_REP];
    ASM_SMT_TAC[RING_SUM_SUPERSET; INT_OF_NUM_LE;
      RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER; RING_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the zero series.                                      *)
(* ------------------------------------------------------------------------- *)

let LRF_COEFF_0 = prove
 (`!(k:A ring) i.
        field k ==> laurent_coeff k i (ring_0(laurent_field k)) = ring_0 k`,
  ASM_SMT_TAC[LRF_EMBED; LAURENT_COEFF_EMBED; LRF_POWSER_CLOSED;
    COEFF_POLY_0]);;
