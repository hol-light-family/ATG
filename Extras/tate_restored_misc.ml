(* ========================================================================= *)
(* Lemmas and definitions on elliptic curves over Q for Tate's algorithm     *)
(* and Szpiro's conjecture in this directory.                                *)
(*                                                                           *)
(* They belong to six files of Elliptic/ that are cut down in this           *)
(* repository (the notice at their heads says so): the headline theorems of  *)
(* the repository do not need them. Tate's algorithm over Q, the conductor   *)
(* and Szpiro's conjecture (Extras/tate_algorithm.ml,                        *)
(* Extras/abc_app_szpiro.ml) do, so they stand here, with the statements and *)
(* proofs that they have in the full files, in the order of those files.     *)
(*                                                                           *)
(* - Of Elliptic/ecgroup.ml: EC_C_RELATION (1728 Delta = c4^3 - c6^2 over a  *)
(*   ring).                                                                  *)
(* - Of Elliptic/canheight.ml: EC_COV_RATIONAL (a change of variables with   *)
(*   rational u, r, s, t takes a model over Q to a model over Q).            *)
(* - Of Elliptic/nagell.ml: the tactic INTEGER_CLOSED_TAC for goals          *)
(*   integer t, by the closure rules INTEGER_CLOSED of Library/floor.ml.     *)
(* - Of Elliptic/edsval.ml: RAT_PMULT_COPRIME_MUL (a factor prime to p does  *)
(*   not change the level rat_pmult p k).                                    *)
(* - Of Elliptic/frey.ml: EC_REDUCE_C4 (c4 of the reduction modulo p of a    *)
(*   p-integral model is the reduction of c4), and the definitions of good   *)
(*   and of multiplicative reduction of a p-integral model at p,             *)
(*   ec_good_reduction (p does not divide Delta) and                         *)
(*   ec_multiplicative_reduction (p divides Delta and not c4).               *)
(* - Of Elliptic/nfreduce.ml, the case k = Q of the notions over a number    *)
(*   field: RAT_PRIME_IDEALS (the nonzero primes of O_Q = Z are the ideals   *)
(*   rat_prime p = pZ), PID_RING_OF_INTEGERS_RATIONAL_FIELD (O_Q is a        *)
(*   principal ideal domain) and RAT_PMULT_NF (rat_pmult p k is nf_pmult at  *)
(*   rational_field and rat_prime p).                                        *)
(* Priority: real, as in those files.                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/nfreduce.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Of Elliptic/ecgroup.ml: the relation between c4, c6 and the discriminant. *)
(* ------------------------------------------------------------------------- *)

let EC_C_RELATION = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_mul f (ring_of_num f 1728) (ec_disc(f,a1,a2,a3,a4,a6)) =
            ring_sub f (ring_pow f (ec_c4(f,a1,a2,a3,a4,a6)) 3)
                       (ring_pow f (ec_c6(f,a1,a2,a3,a4,a6)) 2)`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_c6; ec_disc] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Of Elliptic/canheight.ml: changes of variables over Q.                    *)
(* ------------------------------------------------------------------------- *)

let EC_COV_RATIONAL = prove
 (`!a1 a2 a3 a4 a6 u r s t.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t
        ==> ?b1 b2 b3 b4 b6.
                ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
                (rational_field,b1,b2,b3,b4,b6) /\
                rational b1 /\ rational b2 /\ rational b3 /\
                rational b4 /\ rational b6`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  REWRITE_TAC[GSYM IN_RATIONAL_FIELD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM IN_RATIONAL_FIELD]) THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Of Elliptic/nagell.ml: a tactic for integrality.                          *)
(* ------------------------------------------------------------------------- *)

let INTEGER_CLOSED_TAC : tactic =
  let ths = CONJUNCTS INTEGER_CLOSED in
  let tac th = if is_imp(snd(strip_forall(concl th)))
               then MATCH_MP_TAC th THEN REPEAT CONJ_TAC
               else MATCH_ACCEPT_TAC th in
  REPEAT(FIRST (FIRST_ASSUM ACCEPT_TAC :: map tac ths));;

(* ------------------------------------------------------------------------- *)
(* Of Elliptic/edsval.ml: levels and factors prime to p.                     *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_COPRIME_MUL = prove
 (`!p k m x. prime p /\ ~(p divides m)
             ==> (rat_pmult p k (&m * x) <=> rat_pmult p k x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `x = inv(&m) * (&m * x)` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(&m:real = &0)` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ] THEN DISCH_THEN SUBST_ALL_TAC THEN
        ASM_MESON_TAC[DIVIDES_0];
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = 0 + k`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    ASM_SIMP_TAC[RAT_PINT_INV_NUM];
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = 0 + k`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_SIMP_TAC[RAT_PMULT_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* Of Elliptic/frey.ml: reduction types of p-integral models over Q.         *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCE_C4 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            ec_c4(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                  rat_reduce p a3,rat_reduce p a4,rat_reduce p a6) =
            rat_reduce p (ec_c4(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  W(fun (asl,w) ->
    MP_TAC(RAT_REDUCE_RULE (ASSUME `prime p`)
     (map ASSUME [`rat_pint p a1`; `rat_pint p a2`; `rat_pint p a3`;
                  `rat_pint p a4`; `rat_pint p a6`]) (rand(lhand w)))) THEN
  SIMP_TAC[]);;

let ec_good_reduction = new_definition
 `ec_good_reduction p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))`;;

let ec_multiplicative_reduction = new_definition
 `ec_multiplicative_reduction p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;;

(* ------------------------------------------------------------------------- *)
(* Of Elliptic/nfreduce.ml: the case k = Q and P = pZ.                       *)
(* ------------------------------------------------------------------------- *)

let RAT_PRIME_IDEALS = prove
 (`(!P. prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0 rational_field})
       ==> ?p. prime p /\ P = rat_prime p) /\
  (!p q. prime p /\ prime q /\ rat_prime p = rat_prime q ==> p = q)`,
  CONJ_TAC THENL
   [MP_TAC(ISPEC `real_ring` RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    REWRITE_TAC[GSYM rational_field] THEN
    REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR; REAL_RING_OF_NUM;
                REAL_RING_CLAUSES; RATIONAL_FIELD_CLAUSES; rat_prime] THEN
    MESON_TAC[];
    REWRITE_TAC[rat_prime] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `p:num`] SEX_RAT_IDEAL_NUM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SEX_RAT_IDEAL_NUM; DIVIDES_REFL] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN MESON_TAC[]]);;

let PID_RING_OF_INTEGERS_RATIONAL_FIELD = prove
 (`PID(ring_of_integers rational_field)`,
  SUBGOAL_THEN
   `ring_isomorphism(integer_ring,ring_of_integers rational_field) real_of_int`
  MP_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM; ring_homomorphism; RING_OF_INTEGERS;
                INTEGER_RING; RATIONAL_FIELD_CLAUSES;
                RING_OF_INTEGERS_RATIONAL_FIELD] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; EXTENSION; IN_IMAGE] THEN
    REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT;
                int_add_th; int_mul_th; int_neg_th; int_of_num_th] THEN
    REWRITE_TAC[INTEGER_AS_REAL_OF_INT; GSYM int_eq];
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_PIDNESS) THEN
    REWRITE_TAC[PID_INTEGER_RING]]);;

let RAT_PMULT_NF = prove
 (`!p k x. prime p
           ==> (rat_pmult p k x <=>
                nf_pmult rational_field (rat_prime p) k x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rat_pmult; RAT_PINT_NF] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  SUBGOAL_THEN `~(&p:real = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
    `dedekind_valuation (ring_of_integers rational_field,rational_field) I
     (rat_prime p) (&p) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `rat_prime p`] NF_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; RATIONAL_FIELD_OPS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nf_pint; nf_pmult; IN_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(&p pow k = &0) /\ rational(&p pow k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_NZ; RATIONAL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN `rational (x / &p pow k) <=> rational x` SUBST1_TAC THENL
   [EQ_TAC THEN SIMP_TAC[RATIONAL_CLOSED] THEN DISCH_TAC THEN
    SUBGOAL_THEN `x = x / &p pow k * &p pow k` SUBST1_TAC THENL
     [UNDISCH_TAC `~(&p pow k = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[RATIONAL_CLOSED]];
    ALL_TAC] THEN
  ASM_CASES_TAC `rational x` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0] THEN
  SUBGOAL_THEN `x / &p pow k =
                ring_div rational_field x (ring_pow rational_field (&p) k)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NUMBER_FIELD_VALUATION_DIV o
    rand o lhand o snd) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
               RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; RATIONAL_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&p:real`; `k:num`]
    NUMBER_FIELD_VALUATION_POW) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                  RATIONAL_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
