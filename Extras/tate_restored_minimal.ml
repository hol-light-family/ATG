(* ========================================================================= *)
(* Definitions and lemmas on changes of variables of Weierstrass models,     *)
(* on p-minimal models and on the rational models of an elliptic curve       *)
(* over Q, for Tate's algorithm and Szpiro's conjecture in this directory.   *)
(*                                                                           *)
(* They belong to Elliptic/minimal.ml, a file that is cut down in this       *)
(* repository (the notice at its head says so): the headline theorems of the *)
(* repository do not need them. Tate's algorithm over Q, the conductor and   *)
(* Szpiro's conjecture (Extras/tate_algorithm.ml, Extras/abc_app_szpiro.ml)  *)
(* do, so they stand here, with the statements and proofs that they have in  *)
(* the full file, in the order of that file.                                 *)
(*                                                                           *)
(* - Changes of variables (u,r,s,t) over a field compose, have an identity   *)
(*   and inverses (EC_COV_COMPOSE, EC_COV_ID, EC_COV_INVERSE; the tactic     *)
(*   COV2_RING_TAC).                                                         *)
(* - Over Q: c4 and Delta scale by u^-4 and u^-12                            *)
(*   (EC_RATIONAL_COV_INVARIANTS), and a nonzero rational u has positive     *)
(*   valuation at p or a p-integral inverse (RAT_PMULT_UNIT_CASES).          *)
(* - ec_pminimal p a: the model a is p-integral and no p-integral model of   *)
(*   the curve has a discriminant of smaller valuation at p. A p-integral    *)
(*   model with p not dividing c4 is p-minimal (EC_PMINIMAL_C4).             *)
(* - ec_rational_model a b: a rational change of variables with u nonzero    *)
(*   takes the model a to the model b; this is reflexive and transitive      *)
(*   (EC_RATIONAL_MODEL_REFL, EC_RATIONAL_MODEL_TRANS, from                  *)
(*   EC_COV_REACHABLE). The notions of a curve, ec_good_at and               *)
(*   ec_semistable_at (some rational model has good, respectively good or    *)
(*   multiplicative, reduction at p), do not depend on the model             *)
(*   (EC_GOOD_AT_MODEL), and a model with such a reduction shows them        *)
(*   (EC_GOOD_AT_SELF).                                                      *)
(* Priority: real, as in that file.                                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/minimal.ml";;
needs "Extras/tate_restored_misc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Composition, identity and inverse of changes of variables, over any       *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let COV2_RING_TAC : tactic =
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_INV_MUL; RING_MUL] THEN
  SUBGOAL_THEN `ring_mul f u1 (ring_inv f u1) = ring_1 (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f u2 (ring_inv f u2) = ring_1 (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u1 IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u2 IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f u1:A`,`v1:A`) THEN
  SPEC_TAC(`ring_inv f u2:A`,`v2:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;;

let EC_COV_COMPOSE = prove
 (`!f a1 a2 a3 a4 a6 u1 r1 s1 t1 u2 r2 s2 t2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u1 IN ring_carrier f /\ r1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\
        u2 IN ring_carrier f /\ r2 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\ ~(u2 = ring_0 f)
        ==> ec_cov(ec_cov(f,a1,a2,a3,a4,a6) (u1,r1,s1,t1)) (u2,r2,s2,t2) =
            ec_cov(f,a1,a2,a3,a4,a6)
             (ring_mul f u1 u2,
              ring_add f r1 (ring_mul f (ring_pow f u1 2) r2),
              ring_add f s1 (ring_mul f u1 s2),
              ring_add f t1
               (ring_add f (ring_mul f (ring_pow f u1 2) (ring_mul f s1 r2))
                           (ring_mul f (ring_pow f u1 3) t2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN COV2_RING_TAC);;

let EC_COV_ID = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,ring_0 f,ring_0 f,ring_0 f) =
            (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_COV_INVERSE = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_cov(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
             (ring_inv f u,
              ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)),
              ring_neg f (ring_mul f s (ring_inv f u)),
              ring_mul f (ring_sub f (ring_mul f r s) t)
                         (ring_pow f (ring_inv f u) 3)) =
            (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv f u IN ring_carrier f /\ ~(ring_inv f u = ring_0 f) /\
                ring_mul f u (ring_inv f (u:A)) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (lhand o rand) EC_COV_COMPOSE (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f u (ring_inv f u) = ring_1 f /\
    ring_add f r (ring_mul f (ring_pow f u 2)
      (ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)))) = ring_0 f /\
    ring_add f s (ring_mul f u (ring_neg f (ring_mul f s (ring_inv f u)))) =
    ring_0 f /\
    ring_add f t
     (ring_add f
       (ring_mul f (ring_pow f u 2)
          (ring_mul f s
            (ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)))))
       (ring_mul f (ring_pow f u 3)
         (ring_mul f (ring_sub f (ring_mul f r s) t)
                     (ring_pow f (ring_inv f u) 3)))) = ring_0 (f:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `ring_mul f u (ring_inv f (u:A)) = ring_1 f` THEN
    UNDISCH_TAC `ring_inv f (u:A) IN ring_carrier f` THEN
    SPEC_TAC(`ring_inv f (u:A)`,`v:A`) THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    MATCH_MP_TAC EC_COV_ID THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over Q: c4 and Delta scale by u^-4 and u^-12, and a nonzero rational u    *)
(* either has positive valuation or a p-integral inverse.                    *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_UNIT_CASES = prove
 (`!p u. prime p /\ rational u /\ ~(u = &0)
         ==> rat_pmult p 1 u \/ rat_pint p (inv u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RAT_PMULT_1] THEN
  ASM_CASES_TAC `rat_pint p u` THENL
   [ASM_MESON_TAC[RAT_PINT_INV]; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(SPECL [`p:num`; `u:real`] RAT_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `inv u = &p * (inv u / &p)` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(&p:real = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      CONV_TAC REAL_FIELD];
    MATCH_MP_TAC RAT_PINT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PINT_NUM THEN ASM_MESON_TAC[PRIME_1]]);;

let EC_RATIONAL_COV_INVARIANTS = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ec_c4(rational_field,b1,b2,b3,b4,b6) =
            ec_c4(rational_field,a1,a2,a3,a4,a6) / u pow 4 /\
            ec_disc(rational_field,b1,b2,b3,b4,b6) =
            ec_disc(rational_field,a1,a2,a3,a4,a6) / u pow 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                 `t:real`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* p-minimal models: p-integral, with v_p(Delta) minimal among the           *)
(* p-integral models of the curve. A p-integral model with p not dividing    *)
(* c4 is p-minimal.                                                          *)
(* ------------------------------------------------------------------------- *)

let ec_pminimal = new_definition
 `ec_pminimal p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        !u r s t b1 b2 b3 b4 b6.
            rational u /\ rational r /\ rational s /\ rational t /\
            ~(u = &0) /\
            ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
            (rational_field,b1,b2,b3,b4,b6) /\
            rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
            rat_pint p b4 /\ rat_pint p b6
            ==> !k. rat_pmult p k (ec_disc(rational_field,a1,a2,a3,a4,a6))
                    ==> rat_pmult p k
                         (ec_disc(rational_field,b1,b2,b3,b4,b6))`;;

let EC_PMINIMAL_C4 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_pminimal] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_C4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`p:num`; `u:real`] RAT_PMULT_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC `~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `ec_c4(rational_field,a1,a2,a3,a4,a6) =
                  ec_c4(rational_field,b1,b2,b3,b4,b6) * u pow 4`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `0 + 4 * 1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    MATCH_MP_TAC RAT_PMULT_POW THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_disc(rational_field,a1,a2,a3,a4,a6) / u pow 12 =
                  ec_disc(rational_field,a1,a2,a3,a4,a6) * inv u pow 12`
    SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = k + 0`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    ASM_SIMP_TAC[RAT_PINT_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Rational models of a curve and the isomorphism-invariant reduction        *)
(* notions.                                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_COV_REACHABLE = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t c1 c2 c3 c4 c6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ((?u' r' s' t'.
                rational u' /\ rational r' /\ rational s' /\ rational t' /\
                ~(u' = &0) /\
                ec_cov(rational_field,a1,a2,a3,a4,a6) (u',r',s',t') =
                (rational_field,c1,c2,c3,c4,c6)) <=>
             (?u' r' s' t'.
                rational u' /\ rational r' /\ rational s' /\ rational t' /\
                ~(u' = &0) /\
                ec_cov(rational_field,b1,b2,b3,b4,b6) (u',r',s',t') =
                (rational_field,c1,c2,c3,c4,c6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `u':real` (X_CHOOSE_THEN `r':real`
   (X_CHOOSE_THEN `s':real` (X_CHOOSE_THEN `t':real` STRIP_ASSUME_TAC)))) THENL
   [SUBGOAL_THEN `rational b1 /\ rational b2 /\ rational b3 /\
                    rational b4 /\ rational b6`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                      `u:real`; `r:real`; `s:real`; `t:real`]
        EC_COV_RATIONAL) THEN
        ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                     `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                     `t:real`] EC_COV_INVERSE) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                   RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `b1:real`; `b2:real`; `b3:real`;
                     `b4:real`; `b6:real`;
                      `inv u:real`; `--(r * inv u pow 2):real`;
                      `--(s * inv u):real`;
                     `((r * s - t) * inv u pow 3):real`;
                     `u':real`; `r':real`; `s':real`; `t':real`]
        EC_COV_COMPOSE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                     RATIONAL_FIELD_CLAUSES; REAL_INV_EQ_0] THEN
        REPEAT CONJ_TAC THEN RATIONAL_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
      DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
       [`inv u * u':real`; `--(r * inv u pow 2) + inv u pow 2 * r':real`;
        `--(s * inv u) + inv u * s':real`;
        `((r * s - t) * inv u pow 3 + inv u pow 2 * --(s * inv u) * r' +
          inv u pow 3 * t'):real`] THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0] THEN REPEAT CONJ_TAC THEN
      RATIONAL_TAC;
    MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                      `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                      `t:real`;
                      `u':real`; `r':real`; `s':real`; `t':real`]
        EC_COV_COMPOSE) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                      RATIONAL_FIELD_CLAUSES] THEN
      SIMP_TAC[RATIONAL_FIELD_OPS] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
       [`u * u':real`; `r + u pow 2 * r':real`; `s + u * s':real`;
        `t + u pow 2 * s * r' + u pow 3 * t':real`] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE] THEN
    RATIONAL_TAC]);;

let ec_rational_model = new_definition
 `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) <=>
        ?u r s t. rational u /\ rational r /\ rational s /\ rational t /\
                  ~(u = &0) /\
                  ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
                  (rational_field,b1,b2,b3,b4,b6)`;;

let ec_good_at = new_definition
 `ec_good_at p a <=> ?b. ec_rational_model a b /\ ec_good_reduction p b`;;

let ec_semistable_at = new_definition
 `ec_semistable_at p a <=>
        ?b. ec_rational_model a b /\
            (ec_good_reduction p b \/ ec_multiplicative_reduction p b)`;;

let EC_RATIONAL_MODEL_REFL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> ec_rational_model (a1,a2,a3,a4,a6) (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_rational_model] THEN
  MAP_EVERY EXISTS_TAC [`&1`; `&0`; `&0`; `&0`] THEN
  REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_COV_ID) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let EC_RATIONAL_MODEL_TRANS = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> !c. ec_rational_model (b1,b2,b3,b4,b6) c <=>
                ec_rational_model (a1,a2,a3,a4,a6) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_rational_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `r:real`
      (X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real`
        STRIP_ASSUME_TAC))))))))) THEN
  REWRITE_TAC[FORALL_PAIR_THM; ec_rational_model] THEN
  MAP_EVERY X_GEN_TAC [`c1:real`; `c2:real`; `c3:real`; `c4:real`;
                       `c6:real`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_COV_REACHABLE THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  ASM_REWRITE_TAC[]);;

let EC_GOOD_AT_MODEL = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (ec_good_at p (b1,b2,b3,b4,b6) <=>
             ec_good_at p (a1,a2,a3,a4,a6)) /\
            (ec_semistable_at p (b1,b2,b3,b4,b6) <=>
             ec_semistable_at p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[ec_good_at; ec_semistable_at]);;

let EC_GOOD_AT_SELF = prove
 (`!p a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6)
             ==> ec_good_at p (a1,a2,a3,a4,a6)) /\
            (ec_good_reduction p (a1,a2,a3,a4,a6) \/
             ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
             ==> ec_semistable_at p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_RATIONAL_MODEL_REFL) THEN
  REWRITE_TAC[ec_good_at; ec_semistable_at] THEN ASM_MESON_TAC[]);;

prioritize_real();;
prioritize_num();;
