(* ========================================================================= *)
(* Congruent numbers. A rational n > 0 is congruent if it is the area of a   *)
(* right triangle with rational sides, i.e. if y^2 = x^3 - n^2 x has a       *)
(* rational point with y <> 0. A finiteness criterion for E(Q) from a        *)
(* rational 2-isogeny, plus torsion from one good reduction, shows that for  *)
(* n = 1, 2, 3 these curves have only their 2-torsion points over Q.         *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 45 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_congruent_iface = !the_interface;;
let ellport_congruent_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Congruent numbers and the curves y^2 = x^3 - n^2 x.                       *)
(* ------------------------------------------------------------------------- *)

let congruent_number = new_definition
 `congruent_number n <=>
        ?a b c. rational a /\ rational b /\ rational c /\
                &0 < a /\ &0 < b /\ a pow 2 + b pow 2 = c pow 2 /\
                a * b / &2 = n`;;

let RATIONAL_TAC =
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM ACCEPT_TAC ORELSE
         MATCH_ACCEPT_TAC RATIONAL_NUM ORELSE
         FIRST(map MATCH_MP_TAC [RATIONAL_ADD; RATIONAL_SUB; RATIONAL_MUL;
                                 RATIONAL_DIV; RATIONAL_POW; RATIONAL_NEG;
                                 RATIONAL_INV]));;

(* REAL_FIELD with the real equations and inequations of the assumptions.    *)

let CONG_REAL_FIELD_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let t = concl th in
    let e = if is_neg t then rand t else t in
    is_eq e && type_of(lhand e) = `:real`))) THEN
  CONV_TAC REAL_FIELD;;

let CONGRUENT_NUMBER_CURVE = prove
 (`!n. congruent_number n
       ==> ?x y. ec_curve(rational_field,&0,&0,&0,--(n pow 2),&0)
                   (SOME(x,y)) /\
                 ~(y = &0)`,
  GEN_TAC THEN REWRITE_TAC[congruent_number; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`n * (a + c) / b`; `&2 * n pow 2 * (a + c) / b pow 2`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(a = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT CONJ_TAC THEN
  RATIONAL_TAC THEN CONG_REAL_FIELD_TAC);;

let CONGRUENT_NUMBER_CURVE_EQ = prove
 (`!n. rational n /\ &0 < n
       ==> (congruent_number n <=>
            ?x y. ec_curve(rational_field,&0,&0,&0,--(n pow 2),&0)
                    (SOME(x,y)) /\
                  ~(y = &0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [MATCH_ACCEPT_TAC CONGRUENT_NUMBER_CURVE; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; EC_CURVE_RATIONAL_SOME] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!A B C. rational A /\ rational B /\ rational C /\
            ~(A = &0) /\ ~(B = &0) /\
            A pow 2 + B pow 2 = C pow 2 /\ A * B = &2 * n
            ==> congruent_number n`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[congruent_number] THEN
    MAP_EVERY EXISTS_TAC [`abs A`; `abs B`; `C:real`] THEN
    ASM_SIMP_TAC[RATIONAL_ABS; GSYM REAL_ABS_NZ; REAL_POW2_ABS] THEN
    REWRITE_TAC[REAL_ARITH `x * y / &2 = (x * y) / &2`;
                GSYM REAL_ABS_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(x pow 2 - n pow 2) / y`; `&2 * n * x / y`;
    `(x pow 2 + n pow 2) / y`] THEN
  REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_ENTIRE; REAL_LT_IMP_NZ; REAL_OF_NUM_EQ;
               ARITH_EQ] THEN
  CONG_REAL_FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of E(Q) for y^2 = x^3 + a x^2 + b x from the 2-isogeny to      *)
(* y^2 = x^3 - 2a x^2 + (a^2 - 4b) x, when the images of both descent maps   *)
(* alpha and alpha-bar are covered by explicitly given points.               *)
(* ------------------------------------------------------------------------- *)

let ISOG2_RAT_HYPS = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
         ==> field rational_field /\
             ~(ring_of_num rational_field 2 = ring_0 rational_field) /\
             a IN ring_carrier rational_field /\
             b IN ring_carrier rational_field /\
             ~(b = ring_0 rational_field) /\
             ~(ring_sub rational_field (ring_pow rational_field a 2)
                (ring_mul rational_field (ring_of_num rational_field 4) b) =
               ring_0 rational_field) /\
             ring_neg rational_field
              (ring_mul rational_field (ring_of_num rational_field 2) a) =
             --(&2 * a) /\
             ring_sub rational_field (ring_pow rational_field a 2)
              (ring_mul rational_field (ring_of_num rational_field 4) b) =
             a pow 2 - &4 * b /\
             ring_0 rational_field = &0 /\
             rational(--(&2 * a)) /\ rational(a pow 2 - &4 * b) /\
             ~(a pow 2 - &4 * b = &0) /\
             ~((--(&2 * a)) pow 2 - &4 * (a pow 2 - &4 * b) = &0)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
    RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED]);;

let ISOG2_RAT_FACTS = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
   ==> (!p. ec_curve(rational_field,&0,a,&0,b,&0) p
            ==> ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0)
                 (ec_isog2 rational_field (a,b) p) /\
                ec_isog2_dual rational_field (a,b)
                 (ec_isog2 rational_field (a,b) p) =
                ec_add(rational_field,&0,a,&0,b,&0) p p /\
                rational(ec_isog2_alpha rational_field (a,b) p) /\
                ~(ec_isog2_alpha rational_field (a,b) p = &0)) /\
       (!p q. ec_curve(rational_field,&0,a,&0,b,&0) p /\
              ec_curve(rational_field,&0,a,&0,b,&0) q
              ==> ?w. rational w /\
                      ec_isog2_alpha rational_field (a,b)
                       (ec_add(rational_field,&0,a,&0,b,&0) p q) *
                      (ec_isog2_alpha rational_field (a,b) p *
                       ec_isog2_alpha rational_field (a,b) q) = w pow 2) /\
       (!q. ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) q
            ==> rational(ec_isog2_alpha rational_field
                          (--(&2 * a),a pow 2 - &4 * b) q) /\
                ~(ec_isog2_alpha rational_field
                   (--(&2 * a),a pow 2 - &4 * b) q = &0)) /\
       (!q r. ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0)
                q /\
              ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0)
                r
              ==> ?w. rational w /\
                      ec_isog2_alpha rational_field
                       (--(&2 * a),a pow 2 - &4 * b)
                       (ec_add(rational_field,&0,--(&2 * a),&0,
                               a pow 2 - &4 * b,&0) q r) *
                      (ec_isog2_alpha rational_field
                        (--(&2 * a),a pow 2 - &4 * b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * a),a pow 2 - &4 * b) r) = w pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_RAT_HYPS) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`]
                                th))
   [EC_ISOG2_CURVE; EC_ISOG2_DUAL_ISOG2; EC_ISOG2_ALPHA_NONZERO;
    EC_ISOG2_ALPHA_MUL] THEN
  ASM_SMT_TAC[EC_ISOG2_ALPHA_NONZERO; EC_ISOG2_ALPHA_MUL;
    RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD]);;

let ISOG2_RAT_IMAGES = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
   ==> (!r. ec_curve(rational_field,&0,a,&0,b,&0) r
            ==> ((?q. ec_curve(rational_field,&0,--(&2 * a),&0,
                               a pow 2 - &4 * b,&0) q /\
                      ec_isog2_dual rational_field (a,b) q = r) <=>
                 ?w. rational w /\
                     ec_isog2_alpha rational_field (a,b) r = w pow 2)) /\
       (!q. ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) q
            ==> ((?p. ec_curve(rational_field,&0,a,&0,b,&0) p /\
                      ec_isog2 rational_field (a,b) p = q) <=>
                 ?w. rational w /\
                     ec_isog2_alpha rational_field
                      (--(&2 * a),a pow 2 - &4 * b) q = w pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_RAT_HYPS) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `NONE:(real#real)option` THEN
      REWRITE_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point];
      ASM_SMT_TAC[RATIONAL_NUM]];
    ASM_SMT_TAC[EC_ISOG2_DUAL_IMAGE; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD];
    ASM_SMT_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES; ec_curve; ec_isog2;
      RATIONAL_NUM];
    ASM_SMT_TAC[EC_ISOG2_IMAGE; RATIONAL_FIELD_OPS;
      IN_RATIONAL_FIELD]]);;

let ISOG2_RAT_GROUPS = prove
 (`!a b. rational a /\ rational b /\ ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
   ==> abelian_group(ec_group(rational_field,&0,a,&0,b,&0)) /\
       group_carrier(ec_group(rational_field,&0,a,&0,b,&0)) =
       ec_curve(rational_field,&0,a,&0,b,&0) /\
       group_id(ec_group(rational_field,&0,a,&0,b,&0)) = NONE /\
       group_inv(ec_group(rational_field,&0,a,&0,b,&0)) =
       ec_neg(rational_field,&0,a,&0,b,&0) /\
       group_mul(ec_group(rational_field,&0,a,&0,b,&0)) =
       ec_add(rational_field,&0,a,&0,b,&0) /\
       abelian_group(ec_group(rational_field,&0,--(&2 * a),&0,
                              a pow 2 - &4 * b,&0)) /\
       group_carrier(ec_group(rational_field,&0,--(&2 * a),&0,
                              a pow 2 - &4 * b,&0)) =
       ec_curve(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) /\
       group_id(ec_group(rational_field,&0,--(&2 * a),&0,
                         a pow 2 - &4 * b,&0)) = NONE /\
       group_inv(ec_group(rational_field,&0,--(&2 * a),&0,
                          a pow 2 - &4 * b,&0)) =
       ec_neg(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) /\
       group_mul(ec_group(rational_field,&0,--(&2 * a),&0,
                          a pow 2 - &4 * b,&0)) =
       ec_add(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0) /\
       group_homomorphism
        (ec_group(rational_field,&0,a,&0,b,&0),
         ec_group(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0))
        (ec_isog2 rational_field (a,b)) /\
       group_homomorphism
        (ec_group(rational_field,&0,--(&2 * a),&0,a pow 2 - &4 * b,&0),
         ec_group(rational_field,&0,a,&0,b,&0))
        (ec_isog2_dual rational_field (a,b))`,
  ASM_SMT_TAC[ISOG2_RAT_HYPS; EC_ISOG2_HOMOMORPHISM;
    EC_ISOG2_DUAL_HOMOMORPHISM; EC_RATIONAL_GROUP; RATIONAL_NUM;
    EC_DISC_ISOG2_FORM; REAL_ENTIRE; REAL_POW_EQ_0]);;

let GROUP_ISOGENY_HALVING = prove
 (`!G H (phi:A->B) (psi:B->A) t0 s0 x.
        group_homomorphism(G,H) phi /\ group_homomorphism(H,G) psi /\
        (!y. y IN group_carrier G ==> psi(phi y) = group_mul G y y) /\
        (!y. y IN group_carrier G
             ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                       y = group_mul G t (psi q)) /\
        (!q. q IN group_carrier H
             ==> ?s r. s IN s0 /\ r IN group_carrier G /\
                       q = group_mul H s (phi r)) /\
        t0 SUBSET group_carrier G /\ s0 SUBSET group_carrier H /\
        x IN group_carrier G
        ==> ?t s r. t IN t0 /\ s IN s0 /\ r IN group_carrier G /\
                    x = group_mul G (group_mul G t (psi s)) (group_mul G r r)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; GROUP_HOMOMORPHISM_MUL;
    GROUP_MUL_ASSOC]);;

let ISOG2_INT_HYPS = prove
 (`!a b:int.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0)
        ==> rational(real_of_int a) /\ rational(real_of_int b) /\
            ~(real_of_int b = &0) /\
            ~(real_of_int a pow 2 - &4 * real_of_int b = &0)`,
  ASM_SMT_TAC[RATIONAL_REAL_OF_INT]);;

(* If y z and x y z are rational squares and y, z are nonzero, x is one.     *)

let RATIONAL_SQUARE_QUOTIENT = prove
 (`!y z w x. y * z = w pow 2
             ==> rational w /\ ~(y = &0) /\ ~(z = &0) /\
                 (?w1. rational w1 /\ x * y * z = w1 pow 2)
                 ==> ?w2. rational w2 /\ x = w2 pow 2`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `w1 / w` THEN
  ASM_SIMP_TAC[RATIONAL_DIV] THEN CONG_REAL_FIELD_TAC);;

let EC_ISOG2_DUAL_COVER = prove
 (`!a b:int t0 p.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,&0) p /\
        (?t w. t IN t0 /\ rational w /\
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) p *
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
               w pow 2)
        ==> ?t q. t IN t0 /\
                  ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0) q /\
                  p = ec_add(rational_field,&0,real_of_int a,&0,
                             real_of_int b,&0) t
                       (ec_isog2_dual rational_field
                         (real_of_int a,real_of_int b) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(t:(real#real)option) IN t0`)) THEN
  EXISTS_TAC `t:(real#real)option` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                 real_of_int a pow 2 - &4 * real_of_int b,&0) q /\
        ec_isog2_dual rational_field (real_of_int a,real_of_int b) q =
        ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0) p t`
  MP_TAC THENL
   [MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
    MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_IMAGES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th; EC_CURVE_ADD;
      FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM]) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RATIONAL_SQUARE_QUOTIENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:(real#real)option` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_SMT_TAC[IN; abelian_group; GROUP_MUL_ASSOC; GROUP_MUL_LID]);;

let EC_ISOG2_COVER = prove
 (`!a b:int s0 q.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2) /\
        ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                 real_of_int a pow 2 - &4 * real_of_int b,&0) q
        ==> ?s r. s IN s0 /\
                  ec_curve(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0) r /\
                  q = ec_add(rational_field,&0,--(&2 * real_of_int a),&0,
                             real_of_int a pow 2 - &4 * real_of_int b,&0)
                       (ec_neg(rational_field,&0,--(&2 * real_of_int a),&0,
                               real_of_int a pow 2 - &4 * real_of_int b,&0) s)
                       (ec_isog2 rational_field (real_of_int a,real_of_int b)
                         r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option` (X_CHOOSE_THEN `w:real`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP
    (ASSUME `(s:(real#real)option) IN s0`)) THEN
  SUBGOAL_THEN
   `rational(--(&2 * real_of_int a)) /\
    rational(real_of_int a pow 2 - &4 * real_of_int b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?r. ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,&0) r /\
        ec_isog2 rational_field (real_of_int a,real_of_int b) r =
        ec_add(rational_field,&0,--(&2 * real_of_int a),&0,
               real_of_int a pow 2 - &4 * real_of_int b,&0) q s`
  MP_TAC THENL
   [MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
    MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_IMAGES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th; EC_CURVE_ADD;
      FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM]) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RATIONAL_SQUARE_QUOTIENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(real#real)option` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`s:(real#real)option`; `r:(real#real)option`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_SMT_TAC[IN; abelian_group; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
    GROUP_MUL_LID]);;

let EC_ISOG2_FINITE_POINTS = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!p. ec_curve(rational_field,&0,real_of_int a,&0,
                      real_of_int b,&0) p
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) p *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s) = NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MORDELL_WEIL_ISOG2) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  ABBREV_TAC `fi = ec_isog2 rational_field (real_of_int a,real_of_int b)` THEN
  ABBREV_TAC
   `fd = ec_isog2_dual rational_field (real_of_int a,real_of_int b)` THEN
  DISCH_THEN(fun gth ->
    MAP_EVERY ASSUME_TAC (filter (not o is_eq o concl) (CONJUNCTS gth)) THEN
    let gr = REWRITE_RULE[IN] gth in
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t0:(real#real)option->bool) SUBSET group_carrier G /\
      (s0:(real#real)option->bool) SUBSET group_carrier H /\
      (!t. t IN t0 ==> group_mul G t t = group_id G) /\
      (!s. s IN s0 ==> group_mul G (fd s) (fd s) = group_id G) /\
      (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
      (!y. y IN group_carrier G
           ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                     y = group_mul G t (fd q)) /\
      (!q. q IN group_carrier H
           ==> ?s r. s IN IMAGE (group_inv H) s0 /\ r IN group_carrier G /\
                     q = group_mul H s (fi r))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[gr; SUBSET; IN_IMAGE; IN] THEN REPEAT CONJ_TAC THEN
      ASM_SMT_TAC[EC_ISOG2_DUAL_COVER; EC_ISOG2_COVER; IN];
      ALL_TAC]) THEN
  MATCH_MP_TAC GROUP_FG_DOUBLING_FINITE THEN
  EXISTS_TAC `{group_mul G t ((fd:(real#real)option->(real#real)option)
                (group_inv H s)) | t IN t0 /\ s IN s0}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER;
      GROUP_HOMOMORPHISM_INV; ABELIAN_GROUP_MUL_POW; GROUP_INV; GROUP_INV_POW;
      GROUP_POW_2; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((real#real)option)group`;
                   `fi:(real#real)option->(real#real)option`;
                   `fd:(real#real)option->(real#real)option`;
                   `t0:(real#real)option->bool`;
                   `IMAGE (group_inv H) (s0:(real#real)option->bool)`;
                   `x:(real#real)option`] GROUP_ISOGENY_HALVING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s0:(real#real)option->bool) SUBSET group_carrier H` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_INV];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]]);;

let RATIONAL_ISOG2_ALPHA_POINTS = prove
 (`!a b:int t0.
        ~(b = &0) /\
        (!d. d divides b /\ ~(d = &0)
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t * real_of_int d =
                       w pow 2)
        ==> !p. ec_curve(rational_field,&0,real_of_int a,&0,
                         real_of_int b,&0) p
                ==> ?t w. t IN t0 /\ rational w /\
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) p *
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) t =
                          w pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:(real#real)option` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `w1:real`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real#real)option` (X_CHOOSE_THEN `w2:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`t:(real#real)option`; `w1 * w2 / real_of_int d`] THEN
  ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_DIV; RATIONAL_REAL_OF_INT] THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    CONG_REAL_FIELD_TAC]);;

let EC_ISOG2_FINITE = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!d. d divides b /\ ~(d = &0)
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t * real_of_int d =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s)
                  (ec_isog2_dual rational_field
                    (real_of_int a,real_of_int b) s) = NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  ASM_SMT_TAC[EC_ISOG2_FINITE_POINTS; RATIONAL_ISOG2_ALPHA_POINTS]);;

(* ------------------------------------------------------------------------- *)
(* Torsion from one good reduction; a finite E(Q) is all torsion.            *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_FROM_REDUCTION = prove
 (`!p a b c s.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        FINITE s /\
        s SUBSET {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                    P n = NONE} /\
        CARD(group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                    rat_reduce p b,rat_reduce p c)))
        <= CARD s
        ==> {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,&0,a,&0,b,c))
                               P n = NONE} = s`,
  ASM_SMT_TAC[EC_REDUCE_CURVE_GOOD; EC_GROUP_NONSINGULAR; ec_nonsingular;
    EC_CARD_FIBRES; EC_TORSION_REDUCTION_DIVIDES; CARD_SUBSET_EQ; CARD_SUBSET;
      DIVIDES_LE]);;

let EC_RATIONAL_FINITE_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE(group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)))
        ==> {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                     NONE} =
            ec_curve(rational_field,a1,a2,a3,a4,a6)`,
  ASM_SMT_TAC[EC_RATIONAL_GROUP; IN;
    FINITE_GROUP_ELEMENT_ORDER_NONZERO; GROUP_POW_ELEMENT_ORDER]);;

(* ------------------------------------------------------------------------- *)
(* n = 1: y^2 = x^3 - x, isogenous to y^2 = x^3 + 4x.                        *)
(* ------------------------------------------------------------------------- *)

let CONG_INT_DIVIDES_NEG1 = prove
 (`!d:int. d divides --(&1) /\ ~(d = &0) ==> d = &1 \/ d = --(&1)`,
  REWRITE_TAC[INT_DIVIDES_RNEG; INT_DIVIDES_ONE] THEN INT_ARITH_TAC);;

(* The cases of d from `d divides N` (N or its negation a numeral) and a     *)
(* sign condition on d, by trying the numbers up to N.                       *)

let CONG_INT_DIVISORS_TAC N : tactic =
  REWRITE_TAC[INT_DIVIDES_RNEG; DISJ_ACI] THEN X_GEN_TAC `d:int` THEN
  STRIP_TAC THEN MP_TAC(SPECL [`d:int`; N] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ; LEFT_IMP_EXISTS_THM; GSYM LT_SUC_LE] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[INT_ARITH `abs(d:int) = &k <=> d = &k \/ d = -- &k`] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC;;

let CONG_INT_DIVIDES_4 = prove
 (`!d:int. d divides &4 /\ &0 < d ==> d = &1 \/ d = &2 \/ d = &4`,
  CONG_INT_DIVISORS_TAC `4`);;

let CONG1_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&1),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&4,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &4 * x)`,
  ASM_SMT_TAC[EC_CURVE_RATIONAL_SOME]);;

let CONG1_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&1),&0)))`,
  MP_TAC(SPECL [`&0:int`; `--(&1):int`;
                `{NONE, SOME(&0:real,&0:real)}`;
                `{NONE, SOME(&2:real,&4:real)}`] EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&1) = &4`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONG1_CURVE_CLAUSES;
      CONJUNCT1 ec_curve; CONJUNCT1 ec_add; EC_ADD_EQ_NONE;
      RATIONAL_FIELD_CLAUSES; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_SMT_TAC[CONG_INT_DIVIDES_NEG1; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
      RATIONAL_NUM];
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONG1_CURVE_CLAUSES;
      CONJUNCT1 ec_curve; RATIONAL_NUM; ec_isog2_dual; o_THM; ec_isog2;
      RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SIMP_TAC[ec_cov_point; CONJUNCT1 ec_add; RATIONAL_FIELD_OPS;
      IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&4:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONG1_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &4`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG_INT_DIVIDES_4) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MAP_EVERY EXISTS_TAC [`SOME(&2:real,&4:real)`; `w:real`];
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`]] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES]);;

let CONG1_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&1),&0) =
   {NONE, SOME(&0,&0), SOME(&1,&0), SOME(--(&1),&0)}`,
  ASM_SMT_TAC[EC_X3_MINUS_X_TORSION; EC_RATIONAL_FINITE_TORSION; CONG1_FINITE;
    RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM]);;

(* ------------------------------------------------------------------------- *)
(* n = 2: y^2 = x^3 - 4x, whose points were found in flt4.ml.                *)
(* ------------------------------------------------------------------------- *)

let CONG2_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&4),&0) =
   {NONE, SOME(&0,&0), SOME(&2,&0), SOME(--(&2),&0)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
    NOT_IN_EMPTY; option_DISTINCT; option_INJ; PAIR_EQ; IN] THEN CONJ_TAC THENL
  [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP FLT4_CURVE_EXPONENT_TWO th)) THEN
    REWRITE_TAC[FLT4_CURVE_CLAUSES; EC_ADD_EQ_NONE;
                RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RING;
    ASM_SMT_TAC[FLT4_CURVE_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* n = 3: y^2 = x^3 - 9x, isogenous to y^2 = x^3 + 36x. The descent on       *)
(* the latter needs k^2 = a m^4 + b n^4 to have no coprime solutions for     *)
(* (a,b) one of (2,18), (18,2), (3,12), (12,3) and (6,6): look mod 3.        *)
(* The torsion is computed by reduction mod 5.                               *)
(* ------------------------------------------------------------------------- *)

let CONG3_INT_REM_CASES = prove
 (`!x:int. x rem &3 = &0 \/ x rem &3 = &1 \/ x rem &3 = &2`,
  ASM_SMT_TAC[]);;

let CONG3_INT_DIVIDES_SQUARE = prove
 (`!x:int. &3 divides x pow 2 <=> &3 divides x`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  ASM_SMT_TAC[CONG3_INT_REM_CASES]);;

let CONG3_INT_SQUARE_NE_2 = prove
 (`!x:int. ~((x pow 2 == &2) (mod &3))`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  ASM_SMT_TAC[CONG3_INT_REM_CASES]);;

let CONG3_INT_FOURTH = prove
 (`!x:int. ~(&3 divides x) ==> (x pow 4 == &1) (mod &3)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0; GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  ASM_SMT_TAC[CONG3_INT_REM_CASES]);;

let CONG3_INT_SUM4 = prove
 (`!m n:int. coprime(m,n) ==> ~(&3 divides m pow 4 + n pow 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_COPRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `&3:int`) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `m:int` CONG3_INT_REM_CASES) THEN
  STRIP_ASSUME_TAC(SPEC `n:int` CONG3_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG3_INT_CASES = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + &18 * n pow 4) /\
            ~(k pow 2 = &3 * m pow 4 + &12 * n pow 4) /\
            ~(k pow 2 = &6 * m pow 4 + &6 * n pow 4)`,
  (* From k^2 = 3 * (..): 3 divides k, and k is replaced by 3 a.            *)
  let k3 = SUBGOAL_THEN `?a:int. k = &3 * a`
    (X_CHOOSE_THEN `a:int` SUBST_ALL_TAC) THENL
     [REWRITE_TAC[GSYM int_divides] THEN
      ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [ASM_CASES_TAC `&3 divides (m:int)` THENL
     [ALL_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP CONG3_INT_FOURTH) THEN
      REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
      MP_TAC(SPEC `k:int` CONG3_INT_SQUARE_NE_2) THEN
      REWRITE_TAC[int_congruent] THEN
      EXISTS_TAC `&2 * d + &6 * (n:int) pow 4` THEN ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `~(&3 divides (n:int))` ASSUME_TAC THENL
     [ASM_SMT_TAC[INT_COPRIME; INT_REM_EQ_0];
      UNDISCH_TAC `&3 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
    k3 THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CONG3_INT_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    MP_TAC(SPEC `a:int` CONG3_INT_SQUARE_NE_2) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `&6 * (b:int) pow 4 + &2 * d` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    k3 THEN
    MP_TAC(SPEC_ALL CONG3_INT_SUM4) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(a:int) pow 2 - n pow 4` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    k3 THEN
    MP_TAC(SPEC_ALL CONG3_INT_SUM4) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(m:int) pow 4 + n pow 4 - a pow 2` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING]);;

let CONG3_INT_NO_SOLUTIONS = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + &18 * n pow 4) /\
            ~(k pow 2 = &18 * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &3 * m pow 4 + &12 * n pow 4) /\
            ~(k pow 2 = &12 * m pow 4 + &3 * n pow 4) /\
            ~(k pow 2 = &6 * m pow 4 + &6 * n pow 4)`,
  ASM_SMT_TAC[INT_COPRIME_SYM; CONG3_INT_CASES]);;

(* The descent step for y^2 = x^3 + A x^2 + B x at a class d of x: a point   *)
(* with x = d u^2, u = m / n in lowest terms, gives an integer solution of   *)
(* k^2 = d m^4 + A m^2 n^2 + (B / d) n^4.                                    *)

let ISOG2_BAR_DESCENT_INT = prove
 (`!A B d x y u.
        rational y /\ rational u /\ ~(x = &0) /\ ~(d = &0) /\
        integer A /\ integer d /\ integer(B / d) /\
        y pow 2 = x pow 3 + A * x pow 2 + B * x /\
        (!m n k:int.
            coprime(m,n)
            ==> ~(real_of_int k pow 2 =
                  d * real_of_int m pow 4 +
                  A * real_of_int m pow 2 * real_of_int n pow 2 +
                  B / d * real_of_int n pow 4))
        ==> ~(x = d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(MATCH_MP RATIONAL_COPRIME_FRAC (ASSUME `rational u`)) THEN
  REWRITE_TAC[NOT_EXISTS_THM; int_eq; int_of_num_th] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC `k = y * real_of_int n pow 3 / (d * real_of_int m)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`; `int_of_real k`]) THEN
  SUBGOAL_THEN
   `k pow 2 = d * real_of_int m pow 4 +
              A * real_of_int m pow 2 * real_of_int n pow 2 +
              B / d * real_of_int n pow 4`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN CONG_REAL_FIELD_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `integer k`
   (fun th -> ASM_SIMP_TAC[th; REAL_OF_INT_OF_REAL]) THEN
  MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN CONJ_TAC THENL
   [EXPAND_TAC "k" THEN RATIONAL_TAC THEN
    ASM_SIMP_TAC[RATIONAL_REAL_OF_INT; RATIONAL_INTEGER];
    ASM_SMT_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT]]);;

let CONG3_BAR_DESCENT = prove
 (`!x y u d. rational y /\ rational u /\ ~(x = &0) /\
             y pow 2 = x pow 3 + &36 * x /\
             (d = &2 \/ d = &3 \/ d = &6 \/ d = &12 \/ d = &18)
             ==> ~(x = d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ISOG2_BAR_DESCENT_INT THEN
  MAP_EVERY EXISTS_TAC [`&0`; `&36`; `y:real`] THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[INTEGER_CLOSED] THEN
  ASM_SMT_TAC[CONG3_INT_NO_SOLUTIONS; int_eq; int_pow_th; int_add_th;
    int_mul_th; int_of_num_th]);;

let CONG_INT_DIVIDES_NEG9 = prove
 (`!d:int. d divides --(&9) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &3 \/ d = --(&3) \/
               d = &9 \/ d = --(&9)`,
  CONG_INT_DIVISORS_TAC `9`);;

let CONG_INT_DIVIDES_36 = prove
 (`!d:int. d divides &36 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &3 \/ d = &4 \/ d = &6 \/ d = &9 \/
               d = &12 \/ d = &18 \/ d = &36`,
  CONG_INT_DIVISORS_TAC `36`);;

let CONG3_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&9),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - &9 * x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&36,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &36 * x)`,
  ASM_SMT_TAC[EC_CURVE_RATIONAL_SOME]);;

let CONG3_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&9),&0)))`,
  MP_TAC(SPECL [`&0:int`; `--(&9):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(&3,&0), SOME(--(&3),&0)}`;
                `{NONE:(real#real)option}`] EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&9) = &36`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONG3_CURVE_CLAUSES;
      CONJUNCT1 ec_curve; CONJUNCT1 ec_add; EC_ADD_EQ_NONE;
      RATIONAL_FIELD_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_SMT_TAC[CONG_INT_DIVIDES_NEG9; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
      RATIONAL_NUM];
    ASM_SIMP_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point;
      ec_add];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&6`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&36:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONG3_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &36`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG_INT_DIVIDES_36) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`; `&2`] CONG3_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &3`; `&3`] CONG3_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &6`; `&6`] CONG3_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &3`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &12`; `&12`] CONG3_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &18`; `&18`] CONG3_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &6`]] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES]);;

let EC_CURVE_X3_PLUS_X_MOD5 = prove
 (`ec_curve(integer_mod_ring 5,&0,&0,&0,&1,&0) =
   {NONE, SOME(&0,&0), SOME(&2,&0), SOME(&3,&0)}`,
  EC_CURVE_MOD_POINTS_TAC);;

let CONG3_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&0,--(&9),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&0,--(&9),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&3,&0), SOME(--(&3),&0)}`,
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL
   [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint 5 (&0) /\ rat_pint 5 (--(&9)) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,&0,&0,--(&9),&0))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`5`; `&46656:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION THEN EXISTS_TAC `5` THEN
  MP_TAC(SPECL [`5`; `&0`; `--(&9)`; `&0`] EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rat_reduce 5 (&0) = &0 /\ rat_reduce 5 (--(&9)) = &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[int_neg_th; int_of_num_th; RAT_REDUCE_INT];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; EC_CURVE_X3_PLUS_X_MOD5;
    CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&9)`; `&0`]
    EC_RATIONAL_FINITE_TORSION) THEN
  REWRITE_TAC[CONG3_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IN; ec_curve;
    CONG3_CURVE_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let CONG3_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&9),&0) =
   {NONE, SOME(&0,&0), SOME(&3,&0), SOME(--(&3),&0)}`,
  ASM_SMT_TAC[CONG3_TORSION; EC_RATIONAL_FINITE_TORSION; CONG3_FINITE;
    RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_congruent_iface;;
type_invention_error := ellport_congruent_tie;;
