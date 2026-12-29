(* ========================================================================= *)
(* Tate's algorithm at every prime p, including p = 2 and p = 3, global      *)
(* minimal models over Q, and the conductor: the case k = Q and P = pZ of    *)
(* Extras/tate_restored_nftate.ml and Extras/tate_restored_nfminimal.ml.     *)
(*                                                                           *)
(* Only what Szpiro's conjecture (Extras/abc_app_szpiro.ml) stands on is     *)
(* here: the definitions, and the theorems named below.                      *)
(*                                                                           *)
(* The notions over Q are in the language of rat_pint and rat_pmult: the     *)
(* normal forms tate_nf2 ... tate_sf11 and tate_istar p n of Tate's          *)
(* algorithm (Silverman, Advanced Topics in the Arithmetic of Elliptic       *)
(* Curves, IV.9), the tests made after dividing by powers of p (tate_pdisc,  *)
(* tate_istar_disc, tate_disc8), the stopping normal forms                   *)
(* tate_model_kodaira p a K, the Kodaira type ec_tate_kodaira p a of a       *)
(* curve (the type of some p-minimal model of it), the conductor exponent    *)
(* by Ogg's formula f = v(Delta_min) + 1 - m (ec_conductor_exponent, with m  *)
(* the number of components), the conductor ec_conductor, global minimal     *)
(* models (ec_global_minimal) and the minimal discriminant ec_mindisc.       *)
(*                                                                           *)
(* Each of them is the number-field notion at rational_field and             *)
(* rat_prime p (TATE_FORMS_NF, TATE_DISCS_NF, TATE_MODEL_KODAIRA_NF,         *)
(* EC_KODAIRA_TYPE_NF, EC_TATE_KODAIRA_NF, EC_GLOBAL_MINIMAL_NF), and the    *)
(* results over number fields give those over Q: p-integral changes of       *)
(* variables between p-minimal models (EC_COV_PINT_RST, EC_PMINIMAL_COV);    *)
(* global minimal models exist, since O_Q = Z is a principal ideal domain    *)
(* (EC_GLOBAL_MINIMAL_EXISTS), they have integer coefficients                *)
(* (EC_GLOBAL_MINIMAL_INTEGER) and differ by u = 1 or -1 and integral        *)
(* r, s, t (EC_GLOBAL_MINIMAL_UNIQUE), so the minimal discriminant is well   *)
(* defined (EC_MINDISC); and ec_tate_kodaira p a is the Kodaira type of      *)
(* the curve (EC_TATE_KODAIRA).                                              *)
(*                                                                           *)
(* The conductor exponent is Ogg's formula by definition, at every prime;    *)
(* the theorem of Ogg and Saito, which identifies it with the exponent of    *)
(* the Artin conductor at p = 2 and p = 3, is not formalized. Proved         *)
(* (EC_CONDUCTOR_EXPONENT): it is 0 exactly at the primes where the curve    *)
(* has good reduction, 1 exactly at the other primes where it is             *)
(* semistable, and at least 2 where it is not semistable.                    *)
(* Priority: real, as in the files of Elliptic/.                             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/nfminimal.ml";;
needs "Extras/tate_restored_misc.ml";;
needs "Extras/tate_restored_minimal.ml";;
needs "Extras/tate_restored_kodaira.ml";;
needs "Extras/tate_restored_nftate.ml";;
needs "Extras/tate_restored_nfminimal.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Global minimal models and the minimal discriminant.                       *)
(* ------------------------------------------------------------------------- *)

let ec_global_minimal = new_definition
 `ec_global_minimal (a1,a2,a3,a4,a6) <=>
        !p. prime p ==> ec_pminimal p (a1,a2,a3,a4,a6)`;;

let ec_mindisc = new_definition
 `ec_mindisc a =
        @D. ?b1 b2 b3 b4 b6.
              ec_rational_model a (b1,b2,b3,b4,b6) /\
              ec_global_minimal (b1,b2,b3,b4,b6) /\
              ec_disc(rational_field,b1,b2,b3,b4,b6) = D`;;

(* ------------------------------------------------------------------------- *)
(* Changes of variables (u,r,s,t) with u a p-adic unit and r, s, t           *)
(* p-integral: any two p-minimal models of a curve differ by such a change   *)
(* (EC_PMINIMAL_COV below).                                                  *)
(* ------------------------------------------------------------------------- *)

let tate_pcov = new_definition
 `tate_pcov p (u,r,s,t) <=>
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        rat_pint p u /\ rat_pint p (inv u) /\
        rat_pint p r /\ rat_pint p s /\ rat_pint p t`;;

(* ------------------------------------------------------------------------- *)
(* The normal forms of Tate's algorithm (Silverman, Advanced Topics IV.9).   *)
(* rat_pmult p k x says p^k divides x in Z_(p).                              *)
(* nf2: the singular point of the reduction is (0,0).                        *)
(* nf3: additive reduction (p | b2). nf4, nf5, nf6: the tests of steps 3, 4  *)
(* and 5 failed. sf6: the normal form of step 6.                             *)
(* ------------------------------------------------------------------------- *)

let tate_nf2 = new_definition
 `tate_nf2 p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a3 /\ rat_pmult p 1 a4 /\ rat_pmult p 1 a6`;;

let tate_nf3 = new_definition
 `tate_nf3 p (a1,a2,a3,a4,a6) <=>
        tate_nf2 p (a1,a2,a3,a4,a6) /\
        rat_pmult p 1 (ec_b2(rational_field,a1,a2,a3,a4,a6))`;;

let tate_nf4 = new_definition
 `tate_nf4 p (a1,a2,a3,a4,a6) <=>
        tate_nf3 p (a1,a2,a3,a4,a6) /\ rat_pmult p 2 a6`;;

let tate_nf5 = new_definition
 `tate_nf5 p (a1,a2,a3,a4,a6) <=>
        tate_nf4 p (a1,a2,a3,a4,a6) /\
        rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))`;;

let tate_nf6 = new_definition
 `tate_nf6 p (a1,a2,a3,a4,a6) <=>
        tate_nf5 p (a1,a2,a3,a4,a6) /\
        rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))`;;

let tate_sf6 = new_definition
 `tate_sf6 p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 1 a2 /\ rat_pmult p 2 a3 /\
        rat_pmult p 2 a4 /\ rat_pmult p 3 a6`;;

(* The discriminant of the monic cubic T^3 + b T^2 + c T + d, and that of    *)
(* P(T) = T^3 + a2,1 T^2 + a4,2 T + a6,3 (a_i,j = a_i / p^j) at step 6.      *)

let tate_cubic_disc = new_definition
 `tate_cubic_disc b c d =
        b pow 2 * c pow 2 - &4 * c pow 3 - &4 * b pow 3 * d - &27 * d pow 2 +
        &18 * b * c * d`;;

let tate_pdisc = new_definition
 `tate_pdisc p (a1:real,a2:real,a3:real,a4:real,a6:real) =
        tate_cubic_disc (a2 / &p) (a4 / &p pow 2) (a6 / &p pow 3)`;;

(* Level n >= 1 of the I*_n subprocedure (P has a double root, moved to 0).  *)
(* For odd n the test is the quadratic Y^2 + a3,e3 Y - a6,n+3 with           *)
(* e3 = (n + 3) / 2, for even n it is a2,1 X^2 + a4,e4 X + a6,n+3 with       *)
(* e4 = (n + 4) / 2; the type is I*_n when it has distinct roots mod p.      *)

let tate_istar = new_definition
 `tate_istar p n (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 1 a2 /\ ~rat_pmult p 2 a2 /\
        rat_pmult p ((n + 4) DIV 2) a3 /\ rat_pmult p ((n + 5) DIV 2) a4 /\
        rat_pmult p (n + 3) a6`;;

let tate_istar_disc = new_definition
 `tate_istar_disc p n (a1:real,a2:real,a3:real,a4:real,a6:real) =
        if ODD n
        then (a3 / &p pow ((n + 4) DIV 2)) pow 2 + &4 * (a6 / &p pow (n + 3))
        else (a4 / &p pow ((n + 5) DIV 2)) pow 2 -
             &4 * (a2 / &p) * (a6 / &p pow (n + 3))`;;

(* Steps 8-11: P has a triple root, moved to 0; then Y^2 + a3,2 Y - a6,4.    *)

let tate_sf8 = new_definition
 `tate_sf8 p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 a1 /\ rat_pmult p 2 a2 /\ rat_pmult p 2 a3 /\
        rat_pmult p 3 a4 /\ rat_pmult p 4 a6`;;

let tate_disc8 = new_definition
 `tate_disc8 p (a1:real,a2:real,a3:real,a4:real,a6:real) =
        (a3 / &p pow 2) pow 2 + &4 * (a6 / &p pow 4)`;;

let tate_sf9 = new_definition
 `tate_sf9 p (a1,a2,a3,a4,a6) <=>
        tate_sf8 p (a1,a2,a3,a4,a6) /\ rat_pmult p 3 a3 /\ rat_pmult p 5 a6`;;

let tate_sf10 = new_definition
 `tate_sf10 p (a1,a2,a3,a4,a6) <=>
        tate_sf9 p (a1,a2,a3,a4,a6) /\ rat_pmult p 4 a4`;;

let tate_sf11 = new_definition
 `tate_sf11 p (a1,a2,a3,a4,a6) <=>
        tate_sf10 p (a1,a2,a3,a4,a6) /\ rat_pmult p 6 a6`;;

(* ------------------------------------------------------------------------- *)
(* The model (a1,...,a6) is in the normal form where Tate's algorithm stops  *)
(* with type K. A curve has type K at p if some p-minimal model of it does.  *)
(* ------------------------------------------------------------------------- *)

let tate_model_kodaira = new_definition
 `tate_model_kodaira p (a1,a2,a3,a4,a6) K <=>
        (K = Kodaira_I 0 /\ ec_good_reduction p (a1,a2,a3,a4,a6)) \/
        (?n. K = Kodaira_I n /\
             ec_multiplicative_reduction p (a1,a2,a3,a4,a6) /\
             rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n) \/
        (K = Kodaira_II /\ tate_nf3 p (a1,a2,a3,a4,a6) /\ ~rat_pmult p 2 a6) \/
        (K = Kodaira_III /\ tate_nf4 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IV /\ tate_nf5 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))) \/
        (K = Kodaira_Istar 0 /\ tate_sf6 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6))) \/
        (?n. K = Kodaira_Istar n /\ 1 <= n /\
             tate_istar p n (a1,a2,a3,a4,a6) /\
             ~rat_pmult p 1 (tate_istar_disc p n (a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IVstar /\ tate_sf8 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6))) \/
        (K = Kodaira_IIIstar /\ tate_sf9 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 4 a4) \/
        (K = Kodaira_IIstar /\ tate_sf10 p (a1,a2,a3,a4,a6) /\
         ~rat_pmult p 6 a6)`;;

let ec_kodaira_type = new_definition
 `ec_kodaira_type p a K <=>
        ?b. ec_rational_model a b /\ ec_pminimal p b /\
            tate_model_kodaira p b K`;;

let ec_tate_kodaira = new_definition
 `ec_tate_kodaira p a = @K. ec_kodaira_type p a K`;;

(* ------------------------------------------------------------------------- *)
(* The conductor exponent by Ogg's formula f = v(Delta_min) + 1 - m. It is   *)
(* the definition at every prime; at p = 2 and 3 the theorem of Ogg and      *)
(* Saito, which relates it to the Galois conductor, is not proved.           *)
(* EC_CONDUCTOR_EXPONENT below gives f = 0, f = 1 and f >= 2 by the          *)
(* reduction of the curve.                                                   *)
(* ------------------------------------------------------------------------- *)

let ec_conductor_exponent = new_definition
 `ec_conductor_exponent p a =
        if ec_good_at p a then 0
        else (ec_mindisc_pord p a + 1) -
             kodaira_components(ec_tate_kodaira p a)`;;

let ec_conductor = new_definition
 `ec_conductor a =
        nproduct {p | prime p /\ ~ec_good_at p a}
                 (\p. p EXP ec_conductor_exponent p a)`;;

(* ------------------------------------------------------------------------- *)
(* The case k = Q and P = pZ (rat_prime p). The normal forms over Q are      *)
(* those of Extras/tate_restored_nftate.ml at rational_field and             *)
(* rat_prime p (TATE_FORMS_NF); the tests of steps 6 and 8 and of the I*_n   *)
(* subprocedure, made over Q after dividing by powers of p, are the tests    *)
(* of that file multiplied through (TATE_DISCS_NF); the type I_n given by    *)
(* rat_pord is the type given by the exact level of Delta when Delta <> 0    *)
(* (TATE_MODEL_KODAIRA_NF). So the Kodaira type of a curve and global        *)
(* minimal models over Q are the notions over number fields                  *)
(* (EC_KODAIRA_TYPE_NF, EC_TATE_KODAIRA_NF, EC_GLOBAL_MINIMAL_NF).           *)
(* ------------------------------------------------------------------------- *)

let TQN_PRIME = prove
 (`!p. prime p
       ==> number_field rational_field /\
           prime_ideal (ring_of_integers rational_field) (rat_prime p) /\
           ~(rat_prime p = {ring_0 rational_field}) /\
           ~(rat_prime p = {&0})`,
  SIMP_TAC[RAT_PRIME_FACTS; NUMBER_FIELD_RATIONAL_FIELD;
           GSYM(CONJUNCT1 RATIONAL_FIELD_CLAUSES)]);;

let TATE_FORMS_NF = prove
 (`!p a1 a2 a3 a4 a6 n.
        prime p
        ==> (tate_nf2 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf2 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf3 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf3 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf4 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf4 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf5 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf5 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_nf6 p (a1,a2,a3,a4,a6) <=>
             nf_tate_nf6 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf6 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf6 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_istar p n (a1,a2,a3,a4,a6) <=>
             nf_tate_istar rational_field (rat_prime p) n
               (a1,a2,a3,a4,a6)) /\
            (tate_sf8 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf8 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf9 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf9 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf10 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf10 rational_field (rat_prime p) (a1,a2,a3,a4,a6)) /\
            (tate_sf11 p (a1,a2,a3,a4,a6) <=>
             nf_tate_sf11 rational_field (rat_prime p) (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tate_nf2; nf_tate_nf2; tate_nf3; nf_tate_nf3; tate_nf4;
    nf_tate_nf4; tate_nf5; nf_tate_nf5; tate_nf6; nf_tate_nf6; tate_sf6;
    nf_tate_sf6; tate_istar; nf_tate_istar; tate_sf8; nf_tate_sf8;
    tate_sf9; nf_tate_sf9; tate_sf10; nf_tate_sf10; tate_sf11;
    nf_tate_sf11; RAT_PINT_NF; RAT_PMULT_NF]);;

let TATE_DISCS_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6)) <=>
             nf_pmult rational_field (rat_prime p) 7
               (nf_tate_pdisc rational_field (a1,a2,a3,a4,a6))) /\
            (!n. rat_pmult p 1 (tate_istar_disc p n (a1,a2,a3,a4,a6)) <=>
                 nf_tate_istar_dbl rational_field (rat_prime p) n
                   (a1,a2,a3,a4,a6)) /\
            (rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6)) <=>
             nf_tate_dbl8 rational_field (rat_prime p) (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(&p = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[nf_tate_pdisc; nf_cubic_disc; nf_tate_istar_dbl;
              nf_tate_dbl8; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `tate_pdisc p (a1,a2,a3,a4,a6) =
      (a2 pow 2 * a4 pow 2 - &4 * a4 pow 3 - &4 * a2 pow 3 * a6 -
       &27 * a6 pow 2 + &18 * a2 * a4 * a6) / &p pow 6`
    SUBST1_TAC THENL
     [REWRITE_TAC[tate_pdisc; tate_cubic_disc] THEN
      UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RAT_PMULT_NF]];
    GEN_TAC THEN REWRITE_TAC[tate_istar_disc] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
        REWRITE_RULE[ODD_EXISTS]) THEN
      SUBGOAL_THEN `(SUC(2 * m) + 4) DIV 2 = m + 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a3 / &p pow (m + 2)) pow 2 + &4 * a6 / &p pow (SUC(2 * m) + 3) =
        (a3 pow 2 + &4 * a6) / &p pow (SUC(2 * m) + 3)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `SUC(2 * m) + 3 = (m + 2) * 2`] THEN
        REWRITE_TAC[GSYM REAL_POW_POW] THEN
        SUBGOAL_THEN `~(&p pow (m + 2) = &0)` MP_TAC THENL
         [ASM_REWRITE_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
        SPEC_TAC(`&p pow (m + 2)`,`q:real`) THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN
        REWRITE_TAC[ARITH_RULE `1 + SUC(2 * m) + 3 = SUC(2 * m) + 4`] THEN
        ASM_SIMP_TAC[RAT_PMULT_NF]];
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
        REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
      SUBGOAL_THEN `(2 * m + 5) DIV 2 = m + 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a4 / &p pow (m + 2)) pow 2 - &4 * a2 / &p * a6 / &p pow (2 * m + 3) =
        (a4 pow 2 - &4 * a2 * a6) / &p pow ((m + 2) * 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_POW] THEN
        SUBGOAL_THEN `&p pow (2 * m + 3) * &p = (&p pow (m + 2)) pow 2`
        MP_TAC THENL
         [REWRITE_TAC[REAL_POW_POW] THEN
          REWRITE_TAC[ARITH_RULE `(m + 2) * 2 = (2 * m + 3) + 1`;
                      REAL_POW_ADD; REAL_POW_1];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(&p pow (m + 2) = &0) /\ ~(&p pow (2 * m + 3) = &0)`
        MP_TAC THENL
         [ASM_REWRITE_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
        SPEC_TAC(`&p pow (m + 2)`,`q:real`) THEN
        SPEC_TAC(`&p pow (2 * m + 3)`,`r:real`) THEN
        UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN
        REWRITE_TAC[ARITH_RULE `1 + (m + 2) * 2 = 2 * m + 5`] THEN
        ASM_SIMP_TAC[RAT_PMULT_NF]]];
    SUBGOAL_THEN
     `tate_disc8 p (a1,a2,a3,a4,a6) = (a3 pow 2 + &4 * a6) / &p pow 4`
    SUBST1_TAC THENL
     [REWRITE_TAC[tate_disc8] THEN
      UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[KODSHORT_PMULT_DIV_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RAT_PMULT_NF]]]);;

let TATE_MODEL_KODAIRA_NF = prove
 (`!p a1 a2 a3 a4 a6 K.
        prime p /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (tate_model_kodaira p (a1,a2,a3,a4,a6) K <=>
             nf_tate_model_kodaira rational_field (rat_prime p)
               (a1,a2,a3,a4,a6) K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
        ==> (rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n <=>
             nf_pmult rational_field (rat_prime p) n
               (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
             ~nf_pmult rational_field (rat_prime p) (n + 1)
               (ec_disc(rational_field,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ec_multiplicative_reduction] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_PINT_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RAT_PORD_EQ] THEN ASM_SIMP_TAC[RAT_PMULT_NF];
    ALL_TAC] THEN
  REWRITE_TAC[tate_model_kodaira; nf_tate_model_kodaira] THEN
  SUBGOAL_THEN
   `!n. (K = Kodaira_I n /\ ec_multiplicative_reduction p (a1,a2,a3,a4,a6) /\
         rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) = n) <=>
        (K = Kodaira_I n /\
         nf_multiplicative_reduction rational_field (rat_prime p)
           (a1,a2,a3,a4,a6) /\
         nf_pmult rational_field (rat_prime p) n
           (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
         ~nf_pmult rational_field (rat_prime p) (n + 1)
           (ec_disc(rational_field,a1,a2,a3,a4,a6)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `ec_multiplicative_reduction p (a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_MULTIPLICATIVE_REDUCTION_NF) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ASM_SIMP_TAC[TATE_FORMS_NF; TATE_DISCS_NF; RAT_PMULT_NF;
                 EC_GOOD_REDUCTION_NF; EC_MULTIPLICATIVE_REDUCTION_NF]]);;

let EC_KODAIRA_TYPE_NF = prove
 (`!p a1 a2 a3 a4 a6 K.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_kodaira_type p (a1,a2,a3,a4,a6) K <=>
             nf_ec_kodaira_type rational_field (rat_prime p)
               (a1,a2,a3,a4,a6) K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kodaira_type; nf_ec_kodaira_type;
              GSYM EC_RATIONAL_MODEL_NF; EXISTS_PAIR_THM] THEN
  REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  W(fun (asl,w) -> let m = lhand(lhand w) in
    ASM_CASES_TAC m THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL (striplist dest_pair (rand(rator m)) @
                  striplist dest_pair (rand m)) KODMIN_MODEL_DISC)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[EC_PMINIMAL_NF; TATE_MODEL_KODAIRA_NF]);;

let EC_TATE_KODAIRA_NF = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_tate_kodaira p (a1,a2,a3,a4,a6) =
            nf_ec_tate_kodaira rational_field (rat_prime p)
              (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_tate_kodaira; nf_ec_tate_kodaira] THEN
  ASM_SIMP_TAC[EC_KODAIRA_TYPE_NF]);;

let EC_GLOBAL_MINIMAL_NF = prove
 (`!a1 a2 a3 a4 a6.
        ec_global_minimal (a1,a2,a3,a4,a6) <=>
        nf_ec_global_minimal rational_field (a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_global_minimal; nf_ec_global_minimal] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC `P:real->bool` (CONJUNCT1 RAT_PRIME_IDEALS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GSYM EC_PMINIMAL_NF];
    ASM_SIMP_TAC[EC_PMINIMAL_NF; RAT_PRIME_FACTS]]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables tate_pcov p (u,r,s,t) with u a p-unit and r, s, t    *)
(* p-integral: between p-integral models with u p-integral, r, s, t are      *)
(* p-integral (EC_COV_PINT_RST, Silverman AEC VII.1.3(d)), and any two       *)
(* p-minimal models differ by such a change (EC_PMINIMAL_COV).               *)
(* ------------------------------------------------------------------------- *)

let EC_COV_PINT_RST = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
        rat_pint p b4 /\ rat_pint p b6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        rat_pint p u /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> rat_pint p r /\ rat_pint p s /\ rat_pint p t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
    `a3:real`; `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
    `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    NF_COV_PINT_RST) THEN
  ASM_SIMP_TAC[GSYM RAT_PINT_NF; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

let EC_PMINIMAL_COV = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> tate_pcov p (u,r,s,t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_PMINIMAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_COV_PINT_RST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[tate_pcov]);;

(* ------------------------------------------------------------------------- *)
(* Global minimal models exist, since O_Q = Z is a principal ideal domain    *)
(* (EC_GLOBAL_MINIMAL_EXISTS, from NF_EC_GLOBAL_MINIMAL_PID); they are       *)
(* integral, two of them differ by u = 1 or -1 and integral r, s, t          *)
(* (EC_GLOBAL_MINIMAL_UNIQUE), and their discriminant is the minimal         *)
(* discriminant ec_mindisc, a nonzero integer (EC_MINDISC).                  *)
(* ------------------------------------------------------------------------- *)

let GMIN_INTEGER_DISC = prove
 (`!a1 a2 a3 a4 a6.
        integer a1 /\ integer a2 /\ integer a3 /\ integer a4 /\ integer a6
        ==> integer(ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  INTEGER_CLOSED_TAC);;

let EC_GLOBAL_MINIMAL_EXISTS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6.
                ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                ec_global_minimal (b1,b2,b3,b4,b6)`,
  REWRITE_TAC[EC_RATIONAL_MODEL_NF; EC_GLOBAL_MINIMAL_NF] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NF_EC_GLOBAL_MINIMAL_PID THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD;
                  PID_RING_OF_INTEGERS_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let EC_GLOBAL_MINIMAL_INTEGER = prove
 (`!a1 a2 a3 a4 a6.
        ec_global_minimal (a1,a2,a3,a4,a6)
        ==> integer a1 /\ integer a2 /\ integer a3 /\
            integer a4 /\ integer a6`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_global_minimal] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. prime p ==> rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
                    rat_pint p a4 /\ rat_pint p a6`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC KODMIN_PMINIMAL_PINT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN REWRITE_TAC[PRIME_2] THEN
    MESON_TAC[RAT_PINT_RATIONAL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_INTEGER THEN
  ASM_SIMP_TAC[]);;

let EC_GLOBAL_MINIMAL_UNIQUE = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        ec_global_minimal (a1,a2,a3,a4,a6) /\
        ec_global_minimal (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> (u = &1 \/ u = -- &1) /\ integer r /\ integer s /\ integer t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p ==> tate_pcov p (u,r,s,t)` MP_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_PMINIMAL_COV) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_global_minimal]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tate_pcov] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integer u /\ integer(inv u) /\ integer r /\ integer s /\
                integer t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_INTEGER THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `u:real` REAL_ABS_INTEGER_LEMMA) THEN
  MP_TAC(SPEC `inv u:real` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[REAL_INV_EQ_0; REAL_ABS_INV] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs u * &1 <= abs u * inv(abs u)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_ABS_ZERO; REAL_MUL_RID]] THEN
  UNDISCH_TAC `&1 <= abs u` THEN REAL_ARITH_TAC);;

let EC_MINDISC = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> integer(ec_mindisc (a1,a2,a3,a4,a6)) /\
            ~(ec_mindisc (a1,a2,a3,a4,a6) = &0) /\
            (!b1 b2 b3 b4 b6.
                ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                ec_global_minimal (b1,b2,b3,b4,b6)
                ==> ec_disc(rational_field,b1,b2,b3,b4,b6) =
                    ec_mindisc (a1,a2,a3,a4,a6)) /\
            (!p. prime p
                 ==> rat_pord p (ec_mindisc (a1,a2,a3,a4,a6)) =
                     ec_mindisc_pord p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_GLOBAL_MINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`]
    KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b6.
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_global_minimal (b1,b2,b3,b4,b6)
        ==> ec_disc(rational_field,b1,b2,b3,b4,b6) =
            ec_disc(rational_field,m1,m2,m3,m4,m6)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_rational_model (m1,m2,m3,m4,m6) (b1,b2,b3,b4,b6)`
    MP_TAC THENL
     [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`]
        EC_RATIONAL_MODEL_TRANS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[ec_rational_model; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_GLOBAL_MINIMAL_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`;
                  `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
      EC_RATIONAL_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_DIV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_mindisc (a1,a2,a3,a4,a6) = ec_disc(rational_field,m1,m2,m3,m4,m6)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_mindisc] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `D:real` THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`m1:real`; `m2:real`; `m3:real`; `m4:real`; `m6:real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GMIN_INTEGER_DISC THEN
    MATCH_MP_TAC EC_GLOBAL_MINIMAL_INTEGER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ec_pminimal p (m1,m2,m3,m4,m6)` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_global_minimal (m1,m2,m3,m4,m6)` THEN
      REWRITE_TAC[ec_global_minimal] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `m1:real`; `m2:real`; `m3:real`; `m4:real`;
                  `m6:real`] EC_MINDISC_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Kodaira type of a curve at p, from the uniqueness of the type under   *)
(* p-integral changes of variables and the existence of the stopping         *)
(* normal form (Extras/tate_restored_nftate.ml): ec_kodaira_type p a K       *)
(* holds for K = ec_tate_kodaira p a and for no other K (EC_TATE_KODAIRA),   *)
(* some p-minimal model of the curve is in the stopping normal form of       *)
(* that type (TAS_CURVE_MODEL), and the type of a model tells its            *)
(* reduction (TAS_TYPE_REDUCTION). The conductor exponent                    *)
(* (EC_CONDUCTOR_EXPONENT).                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* TAS_PROP_TAC proves F from the assumptions by forward chaining over       *)
(* literals: assumptions are split into conjuncts; implications (also those  *)
(* quantified over num variables, instantiated with the free num variables   *)
(* of the goal) are rules; a rule P ==> ~(X /\ Y) is used as P /\ X ==> ~Y,  *)
(* derived equivalences X <=> Y as X ==> Y and Y ==> X. It stops when some   *)
(* literal and its negation are both derived.                                *)
(* ------------------------------------------------------------------------- *)

let TAS_PROP_TAC : tactic =
  let imp_neg_conj = TAUT `(p ==> ~(x /\ y)) ==> (p /\ x ==> ~y)` in
  let iff_imps = TAUT `(x <=> y) ==> (x ==> y) /\ (y ==> x)` in
  let neg_conj = TAUT `~(x /\ y) ==> (x ==> ~y)` in
  fun (asl,w as g) ->
    if not (w = `F`) then failwith "TAS_PROP_TAC" else
    let rec flatten th =
      let c = concl th in
      if is_conj c then flatten (CONJUNCT1 th) @ flatten (CONJUNCT2 th)
      else [th] in
    let ths0 = List.concat (map (flatten o snd) asl) in
    let numvars = setify (filter (fun v -> type_of v = `:num`)
                                 (freesl (map concl ths0))) in
    let rec inst th =
      let c = concl th in
      if is_forall c then
        let v = fst(dest_forall c) in
        if type_of v = `:num`
        then List.concat (map (fun t -> inst (SPEC t th)) numvars)
        else []
      else [th] in
    let ths1 = List.concat (map inst ths0) in
    let rec norm th =
      let c = concl th in
      if is_imp c then
        let r = rand c in
        if is_neg r && is_conj (rand r)
        then norm (MATCH_MP imp_neg_conj th)
        else [th]
      else [] in
    let rules0 = List.concat (map norm ths1) in
    let facts0 = filter (fun th -> not (is_imp (concl th)) &&
                                   not (is_forall (concl th))) ths1 in
    let mem tm facts = exists (fun th -> aconv (concl th) tm) facts in
    let find_fact tm facts = find (fun th -> aconv (concl th) tm) facts in
    let contradiction facts =
      tryfind (fun th ->
        let c = concl th in
        if c = `F` then th
        else if is_neg c then MP (NOT_ELIM th) (find_fact (rand c) facts)
        else fail()) facts in
    let rec add_facts facts rules ths =
      match ths with
        [] -> facts,rules
      | th::rest ->
          let c = concl th in
          if is_conj c then add_facts facts rules
                              (CONJUNCT1 th :: CONJUNCT2 th :: rest)
          else if mem c facts then add_facts facts rules rest
          else if is_iff c then
            let th1,th2 = CONJ_PAIR (MATCH_MP iff_imps th) in
            add_facts (th::facts) (norm th1 @ norm th2 @ rules) rest
          else if is_imp c then add_facts facts (norm th @ rules) rest
          else if is_neg c && is_conj (rand c) then
            add_facts facts (norm (MATCH_MP neg_conj th) @ rules) rest
          else add_facts (th::facts) rules rest in
    let rec loop facts rules =
      try contradiction facts with Failure _ ->
      let rec prove_ant tm =
        if is_conj tm then CONJ (prove_ant (lhand tm)) (prove_ant (rand tm))
        else find_fact tm facts in
      let fire r =
        let th = MP r (prove_ant (lhand (concl r))) in
        if mem (concl th) facts then fail() else th in
      let newths = mapfilter fire rules in
      if newths = [] then failwith "TAS_PROP_TAC: no contradiction" else
      let facts',rules' = add_facts facts rules newths in
      if length facts' = length facts && length rules' = length rules
      then failwith "TAS_PROP_TAC: no contradiction"
      else loop facts' rules' in
    let facts,rules = add_facts [] rules0 facts0 in
    ACCEPT_TAC (loop facts rules) g;;

let TAS_MODEL_PINT = prove
 (`!p a1 a2 a3 a4 a6 K.
        tate_model_kodaira p (a1,a2,a3,a4,a6) K
        ==> rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
            rat_pint p a4 /\ rat_pint p a6`,
  REWRITE_TAC[tate_model_kodaira; ec_good_reduction;
              ec_multiplicative_reduction; tate_nf5; tate_nf4; tate_nf3;
              tate_nf2; tate_sf6; tate_istar; tate_sf10; tate_sf9;
              tate_sf8] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TAS_NEST = prove
 (`!p a1 a2 a3 a4 a6.
        prime p
        ==> (tate_nf3 p (a1,a2,a3,a4,a6)
             ==> tate_nf2 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 1 (ec_b2(rational_field,a1,a2,a3,a4,a6))) /\
            (tate_nf4 p (a1,a2,a3,a4,a6)
             ==> tate_nf3 p (a1,a2,a3,a4,a6) /\ rat_pmult p 2 a6) /\
            (tate_nf5 p (a1,a2,a3,a4,a6)
             ==> tate_nf4 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 3 (ec_b8(rational_field,a1,a2,a3,a4,a6))) /\
            (tate_nf6 p (a1,a2,a3,a4,a6)
             ==> tate_nf5 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 3 (ec_b6(rational_field,a1,a2,a3,a4,a6))) /\
            (tate_sf6 p (a1,a2,a3,a4,a6) ==> tate_nf6 p (a1,a2,a3,a4,a6)) /\
            (!n. 1 <= n /\ tate_istar p n (a1,a2,a3,a4,a6)
                 ==> tate_sf6 p (a1,a2,a3,a4,a6) /\
                     rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6)) /\
                     tate_istar p 1 (a1,a2,a3,a4,a6)) /\
            (!k m. 1 <= k /\ k < m /\ tate_istar p m (a1,a2,a3,a4,a6)
                   ==> tate_istar p k (a1,a2,a3,a4,a6) /\
                       rat_pmult p 1 (tate_istar_disc p k (a1,a2,a3,a4,a6))) /\
            (tate_sf8 p (a1,a2,a3,a4,a6)
             ==> tate_sf6 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 1 (tate_pdisc p (a1,a2,a3,a4,a6))) /\
            (tate_sf9 p (a1,a2,a3,a4,a6)
             ==> tate_sf8 p (a1,a2,a3,a4,a6) /\
                 rat_pmult p 1 (tate_disc8 p (a1,a2,a3,a4,a6))) /\
            (tate_sf10 p (a1,a2,a3,a4,a6)
             ==> tate_sf9 p (a1,a2,a3,a4,a6) /\ rat_pmult p 4 a4) /\
            (tate_sf11 p (a1,a2,a3,a4,a6)
             ==> tate_sf10 p (a1,a2,a3,a4,a6) /\ rat_pmult p 6 a6) /\
            (tate_nf2 p (a1,a2,a3,a4,a6)
             ==> rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
                 (rat_pmult p 1 (ec_b2(rational_field,a1,a2,a3,a4,a6)) <=>
                  rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6)))) /\
            (ec_good_reduction p (a1,a2,a3,a4,a6)
             ==> ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))) /\
            (ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
             ==> rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
                 ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `a1:real`; `a2:real`;
                 `a3:real`; `a4:real`; `a6:real`] NTS_NEST) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  ASM_SIMP_TAC[GSYM TATE_FORMS_NF; GSYM TATE_DISCS_NF;
               GSYM EC_GOOD_REDUCTION_NF;
               GSYM EC_MULTIPLICATIVE_REDUCTION_NF] THEN
  ASM_SIMP_TAC[GSYM RAT_PMULT_NF]);;

let EC_TATE_KODAIRA = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !K. ec_kodaira_type p (a1,a2,a3,a4,a6) K <=>
                K = ec_tate_kodaira p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_KODAIRA_TYPE_NF; EC_TATE_KODAIRA_NF] THEN
  MATCH_MP_TAC NF_EC_TATE_KODAIRA THEN
  ASM_SIMP_TAC[TQN_PRIME] THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let TAS_TYPE_REDUCTION = prove
 (`!p b1 b2 b3 b4 b6 K.
        prime p /\ ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0) /\
        tate_model_kodaira p (b1,b2,b3,b4,b6) K
        ==> (K = Kodaira_I 0 <=> ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_multiplicative_reduction p (b1,b2,b3,b4,b6)
             ==> K = Kodaira_I
                      (rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
                 ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0)) /\
            (ec_additive_reduction p (b1,b2,b3,b4,b6) <=>
             !n. ~(K = Kodaira_I n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`; `K:kodaira`] TAS_MODEL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] EC_PINT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
    `b6:real`] TAS_NEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ec_good_reduction p (b1,b2,b3,b4,b6) <=>
     ~rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
    (ec_multiplicative_reduction p (b1,b2,b3,b4,b6) <=>
     rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6)) /\
     ~rat_pmult p 1 (ec_c4(rational_field,b1,b2,b3,b4,b6))) /\
    (ec_additive_reduction p (b1,b2,b3,b4,b6) <=>
     rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6)) /\
     rat_pmult p 1 (ec_c4(rational_field,b1,b2,b3,b4,b6))) /\
    (rat_pmult p 1 (ec_disc(rational_field,b1,b2,b3,b4,b6)) <=>
     ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction;
                    ec_additive_reduction] THEN
    MP_TAC(SPECL [`p:num`; `1`;
      `ec_disc(rational_field,b1,b2,b3,b4,b6)`] RAT_PMULT_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `tate_model_kodaira p x k`) (concl th))) THEN
  REWRITE_TAC[tate_model_kodaira] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    let c = concl th in
    is_eq c && is_var(rhs c) && type_of(rhs c) = `:num`))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    let c = concl th in
    is_eq c && is_var(lhs c) && type_of(lhs c) = `:kodaira`))) THEN
  REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ;
              TAS_FORALL_NEQ] THEN
  REPEAT CONJ_TAC THEN
  TRY(EQ_TAC) THEN REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))` THEN
      REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `0` THEN REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC) THEN
  TAS_PROP_TAC);;

let TAS_CURVE_MODEL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6.
              ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
              ec_pminimal p (b1,b2,b3,b4,b6) /\
              tate_model_kodaira p (b1,b2,b3,b4,b6)
                                 (ec_tate_kodaira p (a1,a2,a3,a4,a6)) /\
              rational b1 /\ rational b2 /\ rational b3 /\
              rational b4 /\ rational b6 /\
              ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_TATE_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_tate_kodaira p (a1,a2,a3,a4,a6)`) THEN
  REWRITE_TAC[ec_kodaira_type; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
   (X_CHOOSE_THEN `b3:real` (X_CHOOSE_THEN `b4:real`
   (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
         KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[]);;

let EC_CONDUCTOR_EXPONENT = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_conductor_exponent p (a1,a2,a3,a4,a6) = 0 <=>
             ec_good_at p (a1,a2,a3,a4,a6)) /\
            (ec_conductor_exponent p (a1,a2,a3,a4,a6) = 1 <=>
             ec_semistable_at p (a1,a2,a3,a4,a6) /\
             ~ec_good_at p (a1,a2,a3,a4,a6)) /\
            (~ec_semistable_at p (a1,a2,a3,a4,a6)
             ==> 2 <= ec_conductor_exponent p (a1,a2,a3,a4,a6)) /\
            (~ec_good_at p (a1,a2,a3,a4,a6)
             ==> ec_conductor_exponent p (a1,a2,a3,a4,a6) +
                 kodaira_components(ec_tate_kodaira p (a1,a2,a3,a4,a6)) =
                 ec_mindisc_pord p (a1,a2,a3,a4,a6) + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] TAS_CURVE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `b2:real`
   (X_CHOOSE_THEN `b3:real` (X_CHOOSE_THEN `b4:real`
   (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC))))) THEN
  ABBREV_TAC `K = ec_tate_kodaira p (a1,a2,a3,a4,a6)` THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_MINDISC_PORD) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PMINIMAL_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ec_conductor_exponent] THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCTION_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `K:kodaira`] TAS_TYPE_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_MESON_TAC[ARITH_RULE `~(0 = 1)`];
    UNDISCH_TAC
     `ec_multiplicative_reduction p (b1,b2,b3,b4,b6)
      ==> K = Kodaira_I
               (rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))) /\
          ~(rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = 0)` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~ec_good_reduction p (b1,b2,b3,b4,b6)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[kodaira_components] THEN ARITH_TAC;
    SUBGOAL_THEN `~ec_good_reduction p (b1,b2,b3,b4,b6) /\
                  ~ec_multiplicative_reduction p (b1,b2,b3,b4,b6)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `b1:real`; `b2:real`;
                   `b3:real`; `b4:real`; `b6:real`; `K:kodaira`]
           NTS_ADD_LEVEL) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TQN_PRIME) THEN
      ASM_SIMP_TAC[GSYM TATE_MODEL_KODAIRA_NF] THEN ASM_SMT_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `rat_pmult p (kodaira_components K + 1)
                    (ec_disc(rational_field,b1,b2,b3,b4,b6))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RAT_PMULT_NF]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `kodaira_components K + 1`;
                  `ec_disc(rational_field,b1,b2,b3,b4,b6)`]
           RAT_PMULT_PORD) THEN
    ASM_SIMP_TAC[EC_PINT_INVARIANTS] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Every power of p divides 0.                                               *)
(* ------------------------------------------------------------------------- *)

let TEX_PMULT_ZERO = prove
 (`!p k. prime p ==> (rat_pmult p k (&0) <=> T)`,
  MESON_TAC[RAT_PMULT_ZERO; PRIME_1]);;

prioritize_real();;
prioritize_num();;
