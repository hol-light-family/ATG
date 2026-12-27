(* ========================================================================= *)
(* 2-descent for elliptic curves with full rational 2-torsion,               *)
(*                                                                           *)
(*     E: y^2 = (x - e1)(x - e2)(x - e3),                                    *)
(*                                                                           *)
(* over a field and over a number field. The descent map ec_full2_descent,   *)
(* P |-> (x - e1, x - e2) with the classical values at the points of         *)
(* order 2 (Silverman, AEC X.1.4), is a homomorphism into (f*/f*^2)^2        *)
(* (EC_FULL2_DESCENT_ADD) with kernel 2E(f) (EC_FULL2_DESCENT_KERNEL), in    *)
(* any characteristic other than 2. Over a number field k with e_i in O      *)
(* its values have even valuation at every prime not dividing                *)
(* 2 (e1 - e2)(e1 - e3)(e2 - e3) (NF_EC_FULL2_DESCENT_UNRAMIFIED).           *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 72 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nftwist.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfdescent_iface = !the_interface;;
let ellport_nfdescent_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The curve y^2 = (x - e1)(x - e2)(x - e3) as a Weierstrass model.          *)

let ec_full2 = new_definition
 `ec_full2 (f:A ring) (e1,e2,e3) =
        (f,ring_0 f,ring_neg f (ring_add f e1 (ring_add f e2 e3)),ring_0 f,
         ring_add f (ring_mul f e1 e2)
                    (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)),
         ring_neg f (ring_mul f e1 (ring_mul f e2 e3)))`;;

(* The 2-descent map, P |-> (x - e1, x - e2), with the values at the points  *)
(* of order 2 that make it a homomorphism into (f*/f*^2)^2 (Silverman, AEC   *)
(* X.1.4: the three coordinates x - e_i have a square product).              *)

let ec_full2_descent = define
 `(ec_full2_descent (f:A ring) (e1:A,e2:A,e3:A) (NONE:(A#A)option) =
        (ring_1 f,ring_1 f)) /\
  (ec_full2_descent f (e1,e2,e3) (SOME(x:A,y:A)) =
        if x = e1
        then (ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3),
              ring_sub f e1 e2)
        else if x = e2
        then (ring_sub f e2 e1,
              ring_mul f (ring_sub f e2 e1) (ring_sub f e2 e3))
        else (ring_sub f x e1,ring_sub f x e2))`;;

(* The primes of a number field dividing 2 (e1 - e2)(e1 - e3)(e2 - e3).      *)

let nf_full2_bad = new_definition
 `nf_full2_bad (k:A ring) (e1,e2,e3) =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_mul k (ring_of_num k 2)
               (ring_mul k (ring_sub k e1 e2)
                  (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3))) IN P}`;;

(* ------------------------------------------------------------------------- *)
(* The descent map over a field: its values, the homomorphism property       *)
(* modulo squares and the kernel.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The model.                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_FULL2_CURVE = prove
 (`!f e1 e2 e3 x y:A.
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f
        ==> (ec_curve(ec_full2 f (e1,e2,e3)) (SOME(x,y)) <=>
             x IN ring_carrier f /\ y IN ring_carrier f /\
             ring_pow f y 2 =
             ring_mul f (ring_sub f x e1)
               (ring_mul f (ring_sub f x e2) (ring_sub f x e3)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_full2; ec_curve] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  BINOP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values of the descent map.                                            *)
(* ------------------------------------------------------------------------- *)

let FFD_DESCENT_COORDS = prove
 (`!f e1 e2 e3 x y:A.
        ~(e1 = e2)
        ==> FST(ec_full2_descent f (e1,e2,e3) (SOME(x,y))) =
            (if x = e1 then ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3)
             else ring_sub f x e1) /\
            SND(ec_full2_descent f (e1,e2,e3) (SOME(x,y))) =
            (if x = e2 then ring_mul f (ring_sub f e2 e1) (ring_sub f e2 e3)
             else ring_sub f x e2)`,
  ASM_SMT_TAC[ec_full2_descent]);;

let EC_FULL2_DESCENT_NONZERO = prove
 (`!f e1 e2 e3:A p.
        field f /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 f (e1,e2,e3)) p
        ==> FST(ec_full2_descent f (e1,e2,e3) p) IN ring_carrier f /\
            SND(ec_full2_descent f (e1,e2,e3) p) IN ring_carrier f /\
            ~(FST(ec_full2_descent f (e1,e2,e3) p) = ring_0 f) /\
            ~(SND(ec_full2_descent f (e1,e2,e3) p) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_curve(ec_full2 f (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  ASM_SMT_TAC[EC_FULL2_CURVE; RING_1; FIELD_NONTRIVIAL; RING_SUB; RING_MUL;
    INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The descent map is a homomorphism modulo squares.                         *)
(* ------------------------------------------------------------------------- *)

let FFD_SQUARE_CASES = prove
 (`!r u:A.
        u IN ring_carrier r
        ==> (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r (ring_1 r) (ring_1 r)) (ring_1 r) =
                 ring_pow r z 2) /\
            (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r u (ring_1 r)) u = ring_pow r z 2) /\
            (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r u u) (ring_1 r) = ring_pow r z 2) /\
            (?z. z IN ring_carrier r /\
                 ring_mul r (ring_mul r (ring_1 r) u) u = ring_pow r z 2)`,
  REPEAT STRIP_TAC THENL
   [EXISTS_TAC `ring_1 r:A`; EXISTS_TAC `u:A`; EXISTS_TAC `u:A`;
    EXISTS_TAC `u:A`] THEN
  ASM_REWRITE_TAC[RING_1] THEN RING_TAC);;

let FFD_ADD_CORE = prove
 (`!f t e x1 x2 x3 z0 l:A.
        integral_domain f /\
        t IN ring_carrier f /\ e IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        z0 IN ring_carrier f /\ l IN ring_carrier f /\
        ~(t = ring_0 f) /\
        ring_mul f (ring_sub f x1 e)
          (ring_mul f (ring_sub f x2 e) (ring_sub f x3 e)) =
        ring_pow f z0 2 /\
        ring_add f (ring_mul f (ring_mul f (ring_of_num f 2) l) z0)
          (ring_add f (ring_mul f (ring_sub f x1 e) (ring_sub f x2 e))
            (ring_add f (ring_mul f (ring_sub f x1 e) (ring_sub f x3 e))
                        (ring_mul f (ring_sub f x2 e) (ring_sub f x3 e)))) =
        t
        ==> ?z. z IN ring_carrier f /\
                ring_mul f
                 (ring_mul f (if x3 = e then t else ring_sub f x3 e)
                             (if x1 = e then t else ring_sub f x1 e))
                 (if x2 = e then t else ring_sub f x2 e) =
                ring_pow f z 2`,
  let zero_tac =
    SUBGOAL_THEN `z0 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `z0:A`; `2:num`]
        INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      RING_TAC;
      ALL_TAC] in
  let contr_tac =
    zero_tac THEN
    SUBGOAL_THEN `t = ring_0 (f:A ring)` MP_TAC THENL
     [RING_TAC; ASM_REWRITE_TAC[]]
  and wit_tac =
    zero_tac THEN EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> ASM_CASES_TAC (mk_eq(v,`e:A`)) THEN ASM_REWRITE_TAC[])
    [`x1:A`; `x2:A`; `x3:A`] THENL
   [contr_tac; contr_tac; contr_tac; wit_tac; contr_tac; wit_tac; wit_tac;
    EXISTS_TAC `z0:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC]);;

let FFD_ADD_GEN = prove
 (`!f a b c e t (d:(A#A)option->A) p q.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        e IN ring_carrier f /\
        ring_add f (ring_pow f e 3)
          (ring_add f (ring_mul f a (ring_pow f e 2))
                      (ring_add f (ring_mul f b e) c)) = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f e 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a e)) b) = t /\
        ~(t = ring_0 f) /\
        d NONE = ring_1 f /\
        (!x y. d(SOME(x,y)) = if x = e then t else ring_sub f x e) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) p /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) q
        ==> ?z. z IN ring_carrier f /\
                ring_mul f
                 (ring_mul f (d(ec_add(f,ring_0 f,a,ring_0 f,b,c) p q)) (d p))
                 (d q) =
                ring_pow f z 2`,
  let sq_tac x =
    MP_TAC(ISPECL [`f:A ring`;
      subst [x,`x:A`] `if x = e then t else ring_sub f x (e:A)`]
      FFD_SQUARE_CASES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier f` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = `t:A`)) THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f
          ==> (if x = e then t else ring_sub f x e) IN ring_carrier f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ec_curve(f,ring_0 f,a,ring_0 f,b,c) (q:(A#A)option)`;
    `ec_curve(f,ring_0 f,a,ring_0 f,b,c) (p:(A#A)option)`] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`q:(A#A)option`; `p:(A#A)option`] THEN
  ASM_REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM;
    CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add); CONJUNCT1 ec_curve] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[FFD_SQUARE_CASES; RING_1];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    sq_tac `x:A`;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    sq_tac `x:A`;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1
     (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x2) (ring_0 f))) =
    ring_0 (f:A ring)`
  THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                   `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                  EC_ADD_EQ_NONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN sq_tac `x2:A`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                EC_ADD_PARAM) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC
     (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (free_in `d:(A#A)option->A` o concl))) THEN
  MATCH_MP_TAC FFD_ADD_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f (ring_mul f l e) (ring_sub f y1 (ring_mul f l x1)):A`;
    `l:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let EC_FULL2_DESCENT_ADD = prove
 (`!f e1 e2 e3:A p q.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 f (e1,e2,e3)) p /\
        ec_curve(ec_full2 f (e1,e2,e3)) q
        ==> (?z. z IN ring_carrier f /\
                 ring_mul f
                  (ring_mul f
                    (FST(ec_full2_descent f (e1,e2,e3)
                           (ec_add(ec_full2 f (e1,e2,e3)) p q)))
                    (FST(ec_full2_descent f (e1,e2,e3) p)))
                  (FST(ec_full2_descent f (e1,e2,e3) q)) =
                 ring_pow f z 2) /\
            (?z. z IN ring_carrier f /\
                 ring_mul f
                  (ring_mul f
                    (SND(ec_full2_descent f (e1,e2,e3)
                           (ec_add(ec_full2 f (e1,e2,e3)) p q)))
                    (SND(ec_full2_descent f (e1,e2,e3) p)))
                  (SND(ec_full2_descent f (e1,e2,e3) q)) =
                 ring_pow f z 2)`,
  let inst e t d =
    MP_TAC(ISPECL
     [`f:A ring`; `ring_neg f (ring_add f e1 (ring_add f e2 e3)):A`;
      `ring_add f (ring_mul f e1 e2)
         (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)):A`;
      `ring_neg f (ring_mul f e1 (ring_mul f e2 e3)):A`; e; t; d;
      `p:(A#A)option`; `q:(A#A)option`] FFD_ADD_GEN) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_full2]) THEN REWRITE_TAC[ec_full2] THEN
  CONJ_TAC THENL
   [inst `e1:A` `ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3):A`
      `\p:(A#A)option. FST(ec_full2_descent f (e1,e2,e3) p)`;
    inst `e2:A` `ring_mul f (ring_sub f e2 e1) (ring_sub f e2 e3):A`
      `\p:(A#A)option. SND(ec_full2_descent f (e1,e2,e3) p)`] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ec_full2_descent; FFD_DESCENT_COORDS] THEN
  (REPEAT CONJ_TAC THENL
    [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC; RING_TAC;
     ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
       RING_SUB_EQ_0]]));;

(* ------------------------------------------------------------------------- *)
(* Halving: if x0 - e_i = r_i^2 and r1 r2 r3 = y0 then (x0,y0) = 2Q.         *)
(* ------------------------------------------------------------------------- *)

let FFD_NZ4 = INTEGRAL_DOMAIN_RULE
 `!f w a b c:A.
        integral_domain f /\
        w IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(w = ring_0 f) /\ ~(a = ring_0 f) /\
        ~(b = ring_0 f) /\ ~(c = ring_0 f)
        ==> ~(ring_mul f w (ring_mul f a (ring_mul f b c)) = ring_0 f)`;;

let FFD_DOUBLE = prove
 (`!f a b c x1 y1 m x3 y3:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        m IN ring_carrier f /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f m (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b) /\
        x3 = ring_sub f (ring_pow f m 2)
               (ring_add f a (ring_mul f (ring_of_num f 2) x1)) /\
        y3 = ring_neg f (ring_add f (ring_mul f m (ring_sub f x3 x1)) y1)
        ==> SOME(x3,y3) =
            ec_add(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) (SOME(x1,y1))`,
  ASM_SMT_TAC[EC_DESCENT2_HALVE_DOUBLE]);;

let FFD_HALVE = prove
 (`!f e1 e2 e3 x0 y0 r1 r2 r3:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        x0 IN ring_carrier f /\
        r1 IN ring_carrier f /\ r2 IN ring_carrier f /\ r3 IN ring_carrier f /\
        ring_pow f r1 2 = ring_sub f x0 e1 /\
        ring_pow f r2 2 = ring_sub f x0 e2 /\
        ring_pow f r3 2 = ring_sub f x0 e3 /\
        ring_mul f r1 (ring_mul f r2 r3) = y0
        ==> ?q. ec_curve(ec_full2 f (e1,e2,e3)) q /\
                SOME(x0,y0) = ec_add(ec_full2 f (e1,e2,e3)) q q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && rand(concl th) = `y0:A`)) THEN
  SUBGOAL_THEN
   `~(ring_add f r1 r2 = ring_0 f) /\ ~(ring_add f r1 r3 = ring_0 f) /\
    ~(ring_add f r2 r3 = ring_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(e1:A = e2)`; UNDISCH_TAC `~(e1:A = e3)`;
      UNDISCH_TAC `~(e2:A = e3)`] THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e1 = ring_sub f x0 (ring_pow f r1 2) /\
    e2 = ring_sub f x0 (ring_pow f r2 2) /\
    e3 = ring_sub f x0 (ring_pow f r3 2):A`
  MP_TAC THENL [REPEAT CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t THEN DISCH_THEN(K ALL_TAC))
   [`ring_pow f r1 2 = ring_sub f x0 (e1:A)`;
    `ring_pow f r2 2 = ring_sub f x0 (e2:A)`;
    `ring_pow f r3 2 = ring_sub f x0 (e3:A)`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  EXISTS_TAC
   `SOME(ring_add f x0 (ring_add f (ring_mul f r1 r2)
           (ring_add f (ring_mul f r1 r3) (ring_mul f r2 r3))),
         ring_mul f (ring_add f r1 r2)
           (ring_mul f (ring_add f r1 r3)
                       (ring_add f r2 r3))):(A#A)option` THEN
  REWRITE_TAC[ec_full2] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_curve] THEN REPEAT CONJ_TAC THEN
    TRY RING_CARRIER_TAC THEN RING_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC FFD_DOUBLE THEN
  EXISTS_TAC `ring_add f r1 (ring_add f r2 r3):A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    ASM_SIMP_TAC[FFD_NZ4; FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_OF_NUM];
    RING_TAC; RING_TAC; RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the descent map is 2E(f).                                   *)
(* ------------------------------------------------------------------------- *)

let FFD_SQ_ZERO = prove
 (`!f y:A. integral_domain f /\ y IN ring_carrier f /\
           ring_pow f y 2 = ring_0 f
           ==> y = ring_0 f`,
  ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0]);;

let FFD_SQUARE_DIV = prove
 (`!f a b w:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        w IN ring_carrier f /\ ~(b = ring_0 f) /\
        ring_mul f (ring_mul f a b) b = ring_pow f w 2
        ==> ?z. z IN ring_carrier f /\ a = ring_pow f z 2`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_div f w b:A` THEN
  ASM_SIMP_TAC[RING_DIV] THEN FIELD_TAC);;

let EC_FULL2_DESCENT_KERNEL = prove
 (`!f e1 e2 e3:A p.
        field f /\ ~(ring_char f = 2) /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 f (e1,e2,e3)) p
        ==> ((?z1 z2. z1 IN ring_carrier f /\ z2 IN ring_carrier f /\
                      FST(ec_full2_descent f (e1,e2,e3) p) =
                      ring_pow f z1 2 /\
                      SND(ec_full2_descent f (e1,e2,e3) p) =
                      ring_pow f z2 2) <=>
             (?q. ec_curve(ec_full2 f (e1,e2,e3)) q /\
                  p = ec_add(ec_full2 f (e1,e2,e3)) q q))`,
  let inv_tac z =
    SUBGOAL_THEN
     (subst [z,`z:A`]
       `ring_inv f z IN ring_carrier f /\
        ring_mul f z (ring_inv f z) = ring_1 (f:A ring)`)
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC]
  and nz_tac z u v =
    SUBGOAL_THEN (mk_neg(mk_eq(z,`ring_0 (f:A ring)`))) ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC (mk_neg(mk_eq(u,v))) THEN REWRITE_TAC[] THEN RING_TAC;
      ALL_TAC]
  and zero_tac =
    SUBGOAL_THEN `y0 = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC FFD_SQ_ZERO THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_TAC;
      ALL_TAC]
  and fin_tac =
    ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN
    TRY RING_CARRIER_TAC THEN RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f 2:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z1:A` (X_CHOOSE_THEN `z2:A`
      STRIP_ASSUME_TAC));
    ASM_SMT_TAC[EC_FULL2_DESCENT_ADD; EC_FULL2_DESCENT_NONZERO;
      FFD_SQUARE_DIV]] THEN
  UNDISCH_TAC `ec_curve(ec_full2 f (e1,e2,e3)) (p:(A#A)option)` THEN
  MAP_EVERY UNDISCH_TAC
   [`SND(ec_full2_descent f (e1,e2,e3) p) = ring_pow f (z2:A) 2`;
    `FST(ec_full2_descent f (e1,e2,e3) p) = ring_pow f (z1:A) 2`] THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ec_full2; ec_add];
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`]] THEN
  ASM_SIMP_TAC[FFD_DESCENT_COORDS; EC_FULL2_CURVE] THEN
  ASM_CASES_TAC `x0:A = e1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN zero_tac THEN
    nz_tac `z2:A` `e1:A` `e2:A` THEN inv_tac `z2:A` THEN
    MATCH_MP_TAC FFD_HALVE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `z2:A`; `ring_mul f z1 (ring_inv f z2):A`] THEN
    fin_tac;
    ALL_TAC] THEN
  ASM_CASES_TAC `x0:A = e2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN zero_tac THEN
    nz_tac `z1:A` `e1:A` `e2:A` THEN inv_tac `z1:A` THEN
    MATCH_MP_TAC FFD_HALVE THEN
    MAP_EVERY EXISTS_TAC
     [`z1:A`; `ring_0 f:A`; `ring_mul f z2 (ring_inv f z1):A`] THEN
    fin_tac;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  nz_tac `z1:A` `x0:A` `e1:A` THEN nz_tac `z2:A` `x0:A` `e2:A` THEN
  inv_tac `z1:A` THEN inv_tac `z2:A` THEN
  MATCH_MP_TAC FFD_HALVE THEN
  MAP_EVERY EXISTS_TAC
   [`z1:A`; `z2:A`;
    `ring_mul f y0 (ring_mul f (ring_inv f z1) (ring_inv f z2)):A`] THEN
  fin_tac);;

(* ------------------------------------------------------------------------- *)
(* Over a number field: unramified values.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An integer lemma: the parity argument for the valuations of x - e_i.      *)
(* ------------------------------------------------------------------------- *)

let FND_PARITY = prove
 (`!v1 v2 v3 w:int.
        &2 * w = v1 + v2 + v3 /\
        min v2 (&0) <= v1 /\ min v3 (&0) <= v1 /\
        min v1 (&0) <= v2 /\ min v3 (&0) <= v2 /\
        min v1 (&0) <= v3 /\ min v2 (&0) <= v3 /\
        min v1 v2 <= &0 /\ min v1 v3 <= &0 /\ min v2 v3 <= &0
        ==> &2 divides v1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[int_divides] THEN
  ASM_CASES_TAC `v1:int < &0` THENL
   [EXISTS_TAC `w - v1:int`;
    ASM_CASES_TAC `v1:int = &0` THENL
     [EXISTS_TAC `&0:int`; EXISTS_TAC `w:int`]] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN INT_ARITH_TAC);;

let FND_PARITY2 = prove
 (`!v1 v2 v3 w:int.
        &2 * w = v1 + v2 + v3 /\
        min v2 (&0) <= v1 /\ min v3 (&0) <= v1 /\
        min v1 (&0) <= v2 /\ min v3 (&0) <= v2 /\
        min v1 (&0) <= v3 /\ min v2 (&0) <= v3 /\
        min v1 v2 <= &0 /\ min v1 v3 <= &0 /\ min v2 v3 <= &0
        ==> &2 divides v1 /\ &2 divides v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC FND_PARITY THENL
   [MAP_EVERY EXISTS_TAC [`v2:int`; `v3:int`; `w:int`];
    MAP_EVERY EXISTS_TAC [`v1:int`; `v3:int`; `w:int`]] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities, nonzero products and membership in O_k.                  *)
(* ------------------------------------------------------------------------- *)

let FND_RING_SUB_LEMMA = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r b (ring_sub r a b) = a /\
            ring_add r a (ring_neg r (ring_sub r a b)) = b /\
            ring_add r a (ring_neg r b) = ring_sub r a b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FND_RING_SUB_SUB = prove
 (`!r x u w:A.
        x IN ring_carrier r /\ u IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r (ring_sub r x u) (ring_sub r x w) = ring_sub r w u`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FND_RING_SUB_SYM = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r b a = ring_neg r (ring_sub r a b)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Membership of a ring expression over k in O_k for the field named k: the  *)
(* operations of k become those of O_k (by SUBST, since GSYM of the clauses  *)
(* would loop as a rewrite), then RING_CARRIER_TAC.                          *)

let FND_O_TAC =
  MAP_EVERY (fun th -> TRY(SUBST1_TAC(GSYM(ISPEC `k:A ring` th))))
            (CONJUNCTS RING_OF_INTEGERS) THEN
  RING_CARRIER_TAC;;

(* ------------------------------------------------------------------------- *)
(* Valuations: P-units and the ultrametric inequality for x - u, x - w.      *)
(* ------------------------------------------------------------------------- *)

let FND_VAL_UNIT = prove
 (`!k:A ring P u.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\
        ~(u IN P)
        ==> dedekind_valuation (ring_of_integers k,k) I P u = &0`,
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_PRIME_IDEAL;
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS]);;

let FND_VAL_PAIR = prove
 (`!k:A ring P a b.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ~(ring_sub k a b = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_sub k a b) = &0
        ==> min (dedekind_valuation (ring_of_integers k,k) I P b) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P a /\
            min (dedekind_valuation (ring_of_integers k,k) I P a) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P b /\
            min (dedekind_valuation (ring_of_integers k,k) I P a)
                (dedekind_valuation (ring_of_integers k,k) I P b) <= &0`,
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_ADD; FND_RING_SUB_LEMMA;
    NUMBER_FIELD_VALUATION_NEG; RING_SUB; RING_NEG]);;

let FND_VAL_XPAIR = prove
 (`!k:A ring P x u w.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(x = u) /\ ~(x = w) /\ ~(u = w) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_sub k w u) = &0
        ==> min (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x w)) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x u) /\
            min (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x u)) (&0) <=
            dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x w) /\
            min (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x u))
                (dedekind_valuation (ring_of_integers k,k) I P
                 (ring_sub k x w)) <= &0`,
  ASM_SMT_TAC[FND_VAL_PAIR; FND_RING_SUB_SUB; RING_SUB; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The bad element 2 (e1 - e2)(e1 - e3)(e2 - e3) and the bad primes.         *)
(* ------------------------------------------------------------------------- *)

let FND_IDEAL_MUL = prove
 (`!k:A ring P x y.
        ring_ideal (ring_of_integers k) P /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        (x IN P \/ y IN P)
        ==> ring_mul k x y IN P`,
  ASM_SMT_TAC[IN_RING_IDEAL_RMUL; IN_RING_IDEAL_LMUL; RING_OF_INTEGERS]);;

(* Off the bad primes the differences e_i - e_j are P-units.                 *)

let FND_BAD_UNITS = prove
 (`!k:A ring e1 e2 e3 P.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN nf_full2_bad k (e1,e2,e3))
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e1 e2) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e2 e1) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e1 e3) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e3 e1) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e2 e3) = &0 /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k e3 e2) = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_full2_bad; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_of_num k 2 IN ring_carrier(ring_of_integers k) /\
    ring_sub k e1 e2 IN ring_carrier(ring_of_integers k) /\
    ring_sub k e1 e3 IN ring_carrier(ring_of_integers k) /\
    ring_sub k e2 e3 IN ring_carrier(ring_of_integers k) /\
    ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3) IN
    ring_carrier(ring_of_integers k) /\
    ring_mul k (ring_sub k e1 e2)
               (ring_mul k (ring_sub k e1 e3) (ring_sub k e2 e3)) IN
    ring_carrier(ring_of_integers (k:A ring))`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN FND_O_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[FND_IDEAL_MUL; FND_VAL_UNIT; RING_SUB_EQ_0; FND_RING_SUB_SYM;
    NUMBER_FIELD_VALUATION_NEG; RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The descent map is unramified outside the bad primes.                     *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FULL2_DESCENT_UNRAMIFIED = prove
 (`!k:A ring e1 e2 e3 p P.
        number_field k /\
        e1 IN ring_carrier(ring_of_integers k) /\
        e2 IN ring_carrier(ring_of_integers k) /\
        e3 IN ring_carrier(ring_of_integers k) /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN nf_full2_bad k (e1,e2,e3))
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P
                         (FST(ec_full2_descent k (e1,e2,e3) p)) /\
            &2 divides dedekind_valuation (ring_of_integers k,k) I P
                         (SND(ec_full2_descent k (e1,e2,e3) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k /\
    (e3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(ec_full2 k (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_1; INT_DIVIDES_0];
      ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE] THEN STRIP_TAC THEN
  MAP_EVERY (fun e ->
    ASM_CASES_TAC(mk_eq(`x:A`,e)) THEN ASM_SIMP_TAC[FND_BAD_UNITS] THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; RING_SUB; RING_SUB_EQ_0;
                   INT_ADD_LID; INT_DIVIDES_0; FND_BAD_UNITS];
      ALL_TAC]) [`e1:A`; `e2:A`] THEN
  ASM_CASES_TAC `x:A = e3` THENL
   [ASM_SIMP_TAC[INT_DIVIDES_0; FND_BAD_UNITS]; ALL_TAC] THEN
  MATCH_MP_TAC FND_PARITY2 THEN
  MAP_EVERY EXISTS_TAC
   [`dedekind_valuation (ring_of_integers k,k) I P (ring_sub k x e3:A)`;
    `dedekind_valuation (ring_of_integers k,k) I P (y:A)`] THEN
  ASM_SMT_TAC[FND_VAL_XPAIR; NUMBER_FIELD_VALUATION_POW;
    NUMBER_FIELD_VALUATION_MUL; RING_SUB; RING_MUL; RING_SUB_EQ_0;
      FIELD_MUL_EQ_0; RING_POW_ZERO; FND_BAD_UNITS]);;

(* ------------------------------------------------------------------------- *)
(* The squares of an abelian group form a subgroup.                          *)
(* ------------------------------------------------------------------------- *)

let FND_SQUARES_SUBGROUP = prove
 (`!G:A group.
        abelian_group G
        ==> {group_pow G y 2 | y | y IN group_carrier G} subgroup_of G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `2`] ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  REWRITE_TAC[group_image; SIMPLE_IMAGE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfdescent_iface;;
type_invention_error := ellport_nfdescent_tie;;
