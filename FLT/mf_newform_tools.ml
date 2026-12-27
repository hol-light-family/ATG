(* ========================================================================= *)
(* Vocabulary for modular forms in FLT: definitions and one elementary       *)
(* lemma.                                                                    *)
(*                                                                           *)
(* The set hecke_matrices p for a prime p (HNF_PRIME); linear spaces of      *)
(* functions on the upper half-plane (fspace); forms that are the sum of     *)
(* their q-expansion on the upper half-plane (qexp1); roots of unity, Gauss  *)
(* sums, primitive characters and the twist of a form by a character (rootu, *)
(* gsum, primchar, twistop, twist).                                          *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 409 theorems of this file are kept.  *)

needs "FLT/mf_lseries.ml";;
needs "FLT/mf_heckealg.ml";;
needs "FLT/mf_heckechar.ml";;
needs "Library/integer.ml";;

let mf_newform_tools_saved_interface = !the_interface;;
(* The library's Petersson product.                                         *)
needs "Modular/petersson.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The set hecke_matrices p for a prime p.                                   *)
(* ------------------------------------------------------------------------- *)

let HNF_PRIME = prove
 (`!p. prime p
  ==> hecke_matrices p = ring_mat2 (&p) (&0) (&0) (&1) INSERT upmats p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_HECKE_MATRICES; IN_INSERT; IN_UPMATS] THEN
  X_GEN_TAC `M:mat2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `a = 1 \/ a = p` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `a * d = p:num` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC NUMBER_RULE;
      ASM_SMT_TAC[];
      ASM_SMT_TAC[EQ_MULT_LCANCEL; PRIME_0]];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`p:num`; `0`; `1`] THEN
      ASM_SIMP_TAC[MULT_CLAUSES; ARITH];
      MAP_EVERY EXISTS_TAC [`1`; `b:num`; `p:num`] THEN
      ASM_SIMP_TAC[MULT_CLAUSES]]]);;

(* ------------------------------------------------------------------------- *)
(* Abstract spaces of functions on the upper half-plane.                     *)
(* ------------------------------------------------------------------------- *)

let fspace = new_definition
 `fspace (S:(complex->complex)->bool) <=>
        (\z. Cx(&0)) IN S /\
        (!f g a b. f IN S /\ g IN S ==> (\z. a * f z + b * g z) IN S) /\
        (!f g. f IN S /\ (!z. z IN upper_halfplane ==> g z = f z)
         ==> g IN S)`;;

(* ------------------------------------------------------------------------- *)
(* Functions equal to their width-1 q-expansion.                             *)
(* ------------------------------------------------------------------------- *)

let qexp1 = new_definition
 `qexp1 (f:complex->complex) <=>
        !z. z IN upper_halfplane
            ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                (from 0)`;;

(* ------------------------------------------------------------------------- *)
(* Roots of unity and Gauss sums.                                            *)
(* ------------------------------------------------------------------------- *)

let rootu = new_definition
 `rootu r = cexp(Cx(&2) * Cx pi * ii / Cx(&r))`;;

let gsum = new_definition
 `gsum r (chr:num->complex) n =
    vsum {u | u < r} (\u. chr u * rootu r pow (u * n))`;;

(* ------------------------------------------------------------------------- *)
(* Primitive characters.                                                     *)
(* ------------------------------------------------------------------------- *)

let primchar = new_definition
 `primchar r (chr:num->complex) <=>
        dirichlet_character r chr /\
        !d. d divides r /\ d < r
            ==> ?a. (a == 1) (mod d) /\ coprime(a,r) /\ ~(chr a = Cx(&1))`;;

(* ------------------------------------------------------------------------- *)
(* The twist operator.                                                       *)
(* ------------------------------------------------------------------------- *)

let twistop = new_definition
 `twistop r (chr:num->complex) (f:complex->complex) =
    \z. vsum {u | u < r} (\u. cnj(chr u) * f(z + Cx(&u / &r)))`;;

(* ------------------------------------------------------------------------- *)
(* The normalized twist for a primitive character: coefficients psi(n) a(n). *)
(* ------------------------------------------------------------------------- *)

let twist = new_definition
 `twist r (chr:num->complex) f =
    \z. inv(gsum r (\n. cnj(chr n)) 1) * twistop r chr f z`;;

the_interface := mf_newform_tools_saved_interface;;
