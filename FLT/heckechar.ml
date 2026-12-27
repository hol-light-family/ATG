(* ========================================================================= *)
(* Hecke characters and ray classes. For Langlands-Tunnell: the characters   *)
(* of the idele class group and their ray-class bookkeeping, in the          *)
(* conventions of the adele files, whose constants are cited and never       *)
(* restated.                                                                 *)
(*                                                                           *)
(* A Hecke character of a number field k is a function chi on the ideles     *)
(* unit_group(adele_ring k) into complex: a group homomorphism into C^x =    *)
(* unit_group complex_ring, 1 on principal_ideles k, continuous for          *)
(* idele_topology k (hecke_character). The other constants:                  *)
(* unitary_hecke_character, finite_order_hecke_character,                    *)
(* hecke_admits_modulus (through idele_adjuster), higher_units_at (from      *)
(* principal_units), hecke_local_character, hecke_unramified_at,             *)
(* local_character_conductor, uniformizer_idele (the uniformizer choice of   *)
(* hecke_generator) and hecke_arch_character. Ray symbols are                *)
(* divisor_symbol.                                                           *)
(*                                                                           *)
(* Theorems: C^x has no small subgroups: a subgroup of C^x inside the open   *)
(* disc of radius 1 about 1 is trivial (COMPLEX_NO_SMALL_SUBGROUPS); the     *)
(* unfolded definition (HECKE_CHARACTER), the trivial character, products    *)
(* and inverses; finite order implies unitary; U_P^(n) is a decreasing       *)
(* family of subgroups of K_P^x, with the valuation form of idele_adjuster   *)
(* for the P-component of a finite idele                                     *)
(* (HIGHER_UNITS_AT_FINITE_ADELE_VALUATION); every open neighbourhood of 1   *)
(* in the ideles contains a box: an open neighbourhood of 1 at the infinite  *)
(* places times the groups U_P^(n P), with n P = 0 for almost all P          *)
(* (IDELE_TOPOLOGY_NEIGHBOURHOOD); the local character is a character of     *)
(* K_P^x (HECKE_LOCAL_CHARACTER_HOMOMORPHISM); the idele norm of             *)
(* uniformizer_idele k P is 1 / N(P) (IDELE_NORM_UNIFORMIZER_IDELE); a       *)
(* modulus admitted by chi passes to nonzero multiples                       *)
(* (HECKE_ADMITS_MODULUS_MONO); every continuous homomorphism chi from the   *)
(* ideles to C^x, of finite order or not and trivial on the principal ideles *)
(* or not, admits a nonzero modulus (HECKE_CHARACTER_EXISTS_ADMITS_MODULUS); *)
(* for a modulus m admitted by chi, the local character at P is 1 on the     *)
(* units that m fixes (HECKE_ADMITS_MODULUS_LOCAL), chi is unramified at     *)
(* every P that does not contain m (HECKE_ADMITS_MODULUS_UNRAMIFIED), so chi *)
(* is ramified at finitely many P only (HECKE_CHARACTER_FINITELY_RAMIFIED);  *)
(* a unit idele is its cut along a set F of primes (components 1 on F) times *)
(* its F-part (1 at infinity and off F), both unit ideles                    *)
(* (UNIT_IDELES_OUTSIDE_SPLIT); chi is 1 on a unit idele that is 1 at        *)
(* infinity and off a finite set of primes where chi is unramified           *)
(* (HECKE_UNRAMIFIED_FINITE_SUPPORT); so a continuous chi that is unramified *)
(* at every P outside a set S is 1 on every unit idele that is 1 at infinity *)
(* and at every P in S (S need not be finite;                                *)
(* HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL); the conductor exponent c at  *)
(* P is at most the exponent of m at P and the local character is 1 on       *)
(* U_P^(c) (HECKE_ADMITS_MODULUS_CONDUCTOR).                                 *)
(*                                                                           *)
(* HIGHER_UNITS_AT_FINITE_ADELE_VALUATION, IDELE_TOPOLOGY_NEIGHBOURHOOD and  *)
(* COMPLEX_NO_SMALL_SUBGROUPS stay here (the closures of FLT/adeles.ml and   *)
(* FLT/ideles.ml lack the principal units, that of                           *)
(* Multivariate/complex_ring.ml lacks unit groups). The local-idele step     *)
(* inside the proof of HECKE_LOCAL_CHARACTER_HOMOMORPHISM repeats            *)
(* LOCAL_IDELES_UNIT and LOCAL_IDELES_HOMOMORPHISM                           *)
(* (FLT/idelic_compositum.ml, outside this closure). The proofs of           *)
(* UNIT_IDELES_OUTSIDE_SPLIT and HECKE_UNRAMIFIED_FINITE_SUPPORT inline      *)
(* ADELE_RING_UNIT_SND (FLT/adele_ring.ml) by rewriting with adele_ring,     *)
(* PROD_RING and RING_UNIT_PROD_RING, and the F-part in                      *)
(* UNIT_IDELES_OUTSIDE_SPLIT extends LOCAL_IDELES_UNIT from one prime to a   *)
(* set of primes (both outside this closure).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 87 theorems of this file are kept.  *)

needs "FLT/unit_ideles.ml";;
needs "FLT/idele_content.ml";;
needs "FLT/localfield_units.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. The definitions.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* hecke_character k chi: a continuous character of the idele class group,  *)
(* as a function on the ideles that is 1 on the principal ideles.           *)
(* ------------------------------------------------------------------------- *)

let hecke_character = new_definition
 `hecke_character (k:A ring)
    (chi:adele->complex) <=>
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        (!x. x IN principal_ideles k ==> chi x = Cx(&1)) /\
        continuous_map (idele_topology k,euclidean) chi`;;

let unitary_hecke_character = new_definition
 `unitary_hecke_character (k:A ring)
    (chi:adele->complex) <=>
        hecke_character k chi /\
        !x. x IN group_carrier(unit_group(adele_ring k)) ==> norm(chi x) = &1`;;

let finite_order_hecke_character = new_definition
 `finite_order_hecke_character (k:A ring)
    (chi:adele->complex) <=>
        hecke_character k chi /\
        ?n:num. ~(n = 0) /\
                !x. x IN group_carrier(unit_group(adele_ring k))
                    ==> chi x pow n = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_admits_modulus k chi m: chi is 1 on the ideles with infinite part  *)
(* 1, unit components at every prime, and = 1 mod m at the primes           *)
(* containing m (idele_adjuster k m u 1; m = {0} gives exponent 0).         *)
(* ------------------------------------------------------------------------- *)

let hecke_admits_modulus = new_definition
 `hecke_admits_modulus (k:A ring)
    (chi:adele->complex)
    (m:A->bool) <=>
        !u. u IN unit_ideles_outside k {} /\
            FST u = ring_1(infinite_adele_ring k) /\
            idele_adjuster k m u (ring_1 k)
            ==> chi u = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* higher_units_at r P n: U_P^(n) in K_P, the image of principal_units      *)
(* of the completion O_P with its maximal ideal P O_P (the ideal of         *)
(* finite_adele_valuation); n = 0 gives the units of O_P.                   *)
(* ------------------------------------------------------------------------- *)

let higher_units_at = new_definition
 `higher_units_at (r:A ring) (P:A->bool) (n:num) =
        IMAGE (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
              (principal_units (adic_completion_ring r P)
                 (ideal_generated (adic_completion_ring r P)
                    (IMAGE (adic_completion_ring_map r P) P))
                 n)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_local_character k chi P: chi on K_P^x through the local idele      *)
(* with t at P and 1 elsewhere (the term of LOCAL_IDELES_UNIT,              *)
(* FLT/idelic_compositum.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let hecke_local_character = new_definition
 `hecke_local_character (k:A ring)
    (chi:adele->complex)
    (P:A->bool) (t:adic_number) =
        chi(ring_1(infinite_adele_ring k),
            RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                             ~(Q = {ring_0 k})}
              (\Q. if Q = P then t
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_unramified_at k chi P: chi_P is 1 on O_P^x.                         *)
(* ------------------------------------------------------------------------- *)

let hecke_unramified_at = new_definition
 `hecke_unramified_at (k:A ring)
    (chi:adele->complex)
    (P:A->bool) <=>
        !t. t IN higher_units_at (ring_of_integers k) P 0
            ==> hecke_local_character k chi P t = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* local_character_conductor r P chi for a character of K_P^x: the least c   *)
(* with chi = 1 on U_P^(c).                                                  *)
(* ------------------------------------------------------------------------- *)

let local_character_conductor = new_definition
 `local_character_conductor (r:A ring) (P:A->bool)
    (chi:adic_number->complex) =
        minimal c. !t. t IN higher_units_at r P c ==> chi t = Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* uniformizer_idele k P: the local idele of the image in K_P of a chosen w  *)
(* in O_k of P-valuation 1 (the choice of hecke_generator).                  *)
(* ------------------------------------------------------------------------- *)

let uniformizer_idele = new_definition
 `uniformizer_idele (k:A ring) (P:A->bool) =
        (ring_1(infinite_adele_ring k),
         RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
           (\Q. if Q = P
                then finite_adele_map (ring_of_integers k,k) I
                      (@w. w IN ring_carrier(ring_of_integers k) /\
                           ~(w = ring_0 k) /\
                           dedekind_valuation (ring_of_integers k,k) I P w =
                           &1) P
                else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q))))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_arch_character k chi e z, at the place of a complex embedding       *)
(* e: chi of the idele with z at e, cnj z at the conjugate embedding and     *)
(* 1 elsewhere (for e real and z real, z at e alone). The sign of chi at     *)
(* a real e is hecke_arch_character k chi e (--Cx(&1)).                      *)
(* ------------------------------------------------------------------------- *)

let hecke_arch_character = new_definition
 `hecke_arch_character (k:A ring)
    (chi:adele->complex)
    (e:A->complex) (z:complex) =
        chi(RESTRICTION (complex_embeddings k)
              (\e'. if e' = e then z
                    else if e' = RESTRICTION (ring_carrier k) (cnj o e)
                    then cnj z else Cx(&1)),
            ring_1(finite_adele_ring(ring_of_integers k)))`;;

(* ------------------------------------------------------------------------- *)
(* Section 2. No small subgroups of C^x.                                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_NO_SMALL_SUBGROUPS = prove
 (`!(h:complex->bool).
        h subgroup_of unit_group complex_ring /\
        (!z. z IN h ==> norm(z - Cx(&1)) < &1)
        ==> h = {Cx(&1)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP_COMPLEX_RING; SUBSET;
                              IN_ELIM_THM]) THEN
  SUBGOAL_THEN `!(z:complex) n. z IN h ==> z pow n IN h` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN h ==> ~(&1 < norm z)` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`norm(z:complex)`; `&2:real`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[NORM_TRIANGLE_SUB; COMPLEX_NORM_CX; COMPLEX_NORM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN h ==> norm z = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_NZ; REAL_INV_1_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:complex. norm w = &1
                ==> norm(w pow 2 - Cx(&1)) pow 2 =
                    norm(w - Cx(&1)) pow 2 * (&4 - norm(w - Cx(&1)) pow 2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `\x:real. x pow 2`) THEN
    REWRITE_TAC[COMPLEX_SQNORM; COMPLEX_POW_2; RE_SUB; IM_SUB; RE_CX; IM_CX;
                complex_mul; RE; IM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `z:complex` THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. &3 pow j * norm((z:complex) - Cx(&1)) pow 2 <=
        norm(z pow (2 EXP j) - Cx(&1)) pow 2`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow; EXP; COMPLEX_POW_1; REAL_MUL_LID; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP SUC j = 2 EXP j * 2` SUBST1_TAC THENL
     [REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    SUBGOAL_THEN
     `norm(((z:complex) pow (2 EXP j)) pow 2 - Cx(&1)) pow 2 =
      norm(z pow (2 EXP j) - Cx(&1)) pow 2 *
      (&4 - norm(z pow (2 EXP j) - Cx(&1)) pow 2)`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_pow; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!a e:real. a <= e /\ &0 <= e * (&1 - e) ==> &3 * a <= e * (&4 - e)`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_POW_1_LE;
      NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&3:real`; `inv(norm((z:complex) - Cx(&1)) pow 2)`]
    REAL_ARCH_POW) THEN
  REWRITE_TAC[REAL_ARITH `&1 < (&3:real)`] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  MP_TAC(SPECL [`2`; `norm((z:complex) pow (2 EXP j) - Cx(&1))`]
    REAL_POW_1_LE) THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE] THEN
  MP_TAC(SPECL [`inv(norm((z:complex) - Cx(&1)) pow 2)`; `(&3:real) pow j`;
                `norm((z:complex) - Cx(&1)) pow 2`] REAL_LT_RMUL) THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_LT; COMPLEX_NORM_NZ;
    COMPLEX_SUB_0] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Hecke characters: the unfolded definition, the group of        *)
(* Hecke characters, finite order.                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER = prove
 (`!(k:A ring)
    (chi:adele->complex).
        hecke_character k chi <=>
        (!x. x IN group_carrier(unit_group(adele_ring k))
             ==> ~(chi x = Cx(&0))) /\
        (!x y. x IN group_carrier(unit_group(adele_ring k)) /\
               y IN group_carrier(unit_group(adele_ring k))
               ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!x. x IN principal_ideles k ==> chi x = Cx(&1)) /\
        continuous_map (idele_topology k,euclidean) chi`,
  REWRITE_TAC[hecke_character; GROUP_HOMOMORPHISM; UNIT_GROUP_COMPLEX_RING;
    UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; CONJ_ASSOC]);;

let HECKE_CHARACTER_TRIVIAL = prove
 (`!(k:A ring). hecke_character k (\x. Cx(&1))`,
  REWRITE_TAC[HECKE_CHARACTER; COMPLEX_MUL_LID; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]);;

let HECKE_CHARACTER_MUL = prove
 (`!(k:A ring)
    (chi1:adele->complex) chi2.
        hecke_character k chi1 /\ hecke_character k chi2
        ==> hecke_character k (\x. chi1 x * chi2 x)`,
  ASM_SMT_TAC[HECKE_CHARACTER; COMPLEX_ENTIRE; COMPLEX_MUL_LID;
    CONTINUOUS_MAP_COMPLEX_MUL; COMPLEX_MUL_AC]);;

let HECKE_CHARACTER_INV = prove
 (`!(k:A ring)
    (chi:adele->complex).
        number_field k /\ hecke_character k chi
        ==> hecke_character k (\x. inv(chi x))`,
  ASM_SMT_TAC[HECKE_CHARACTER; UNIT_GROUP; COMPLEX_INV_EQ_0;
    COMPLEX_INV_MUL; COMPLEX_INV_1; CONTINUOUS_MAP_COMPLEX_INV;
    TOPSPACE_IDELE_TOPOLOGY]);;

let FINITE_ORDER_HECKE_CHARACTER_UNITARY = prove
 (`!(k:A ring)
    (chi:adele->complex).
        finite_order_hecke_character k chi ==> unitary_hecke_character k chi`,
  ASM_SMT_TAC[finite_order_hecke_character; unitary_hecke_character;
    COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_POW_EQ_1;
    REAL_ABS_NORM]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. Local data: the groups U_P^(n) and their valuation form, K_P^x *)
(* in the ideles and the box neighbourhoods of 1, the local character, the   *)
(* norm of the uniformizer idele; moduli: existence, the local form,         *)
(* unramified places, finite ramification, the conductor.                    *)
(* ------------------------------------------------------------------------- *)

let HIGHER_UNITS_AT_ANTIMONO = prove
 (`!(r:A ring) (P:A->bool) (m:num) (n:num).
        m <= n ==> higher_units_at r P n SUBSET higher_units_at r P m`,
  ASM_SMT_TAC[higher_units_at; IMAGE_SUBSET; PRINCIPAL_UNITS_ANTIMONO;
    RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED]);;

let HIGHER_UNITS_AT_SUBGROUP = prove
 (`!(r:A ring) (P:A->bool) (n:num).
        higher_units_at r P n subgroup_of
        unit_group(fraction_ring(adic_completion_ring r P))`,
  ASM_SMT_TAC[higher_units_at; SUBGROUP_OF_HOMOMORPHIC_IMAGE;
    PRINCIPAL_UNITS_SUBGROUP; GROUP_HOMOMORPHISM_UNIT_GROUP;
    RING_MONOMORPHISM_FRACTIONATE; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let HIGHER_UNITS_AT_FINITE_ADELE_VALUATION = prove
 (`!(r:A ring) P n
    (x:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) x
        ==> (x P IN higher_units_at r P 0 <=>
             finite_adele_valuation r P x = &0) /\
            (x P IN higher_units_at r P n <=>
             finite_adele_valuation r P x = &0 /\
             (x P = ring_1(fraction_ring(adic_completion_ring r P)) \/
              &n <= finite_adele_valuation r P
                     (ring_sub (finite_adele_ring r) x
                               (ring_1(finite_adele_ring r)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring r P)) ((x:finite_adele) P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (finite_adele_ring r) (x:finite_adele)` THEN
    ASM_SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:finite_adele) P IN
    ring_carrier(fraction_ring(adic_completion_ring r P)) /\
    ~(x P = ring_0(fraction_ring(adic_completion_ring r P)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation r P x = &0 <=>
    (x:finite_adele) P IN
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          {u | ring_unit (adic_completion_ring r P) u}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_MONOMORPHISM_UNITS_IMAGE th)]) THEN
    ASM_SMT_TAC[FINITE_ADELE_VALUATION_UNIT; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING_SUB;
    FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(x P = ring_1(fraction_ring(adic_completion_ring r P)) \/
     &n <= dedekind_valuation
            (adic_completion_ring r P,
             fraction_ring(adic_completion_ring r P))
            (ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a})
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P))
            (ring_sub (fraction_ring(adic_completion_ring r P)) (x P)
              (ring_1(fraction_ring(adic_completion_ring r P))))) <=>
    ring_sub (fraction_ring(adic_completion_ring r P))
      ((x:finite_adele) P)
      (ring_1(fraction_ring(adic_completion_ring r P))) IN
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ideal_pow (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P)) n)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[DVR_DEDEKIND_VALUATION_IDEAL_POW; IN_ELIM_THM; RING_SUB;
      RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[higher_units_at; principal_units; IN_IMAGE; IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_1];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_monomorphism; RING_SUB; RING_1; RING_UNIT_IN_CARRIER;
    RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET]);;

let RING_OF_INTEGERS_DEDEKIND_0 = prove
 (`!k:A ring.
        number_field k
        ==> dedekind_domain(ring_of_integers k) /\
            ring_0(ring_of_integers k) = ring_0 k`,
  SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

(* The higher unit groups are a neighbourhood basis at 1 in K_P.             *)
let HIGHER_UNITS_AT_BASIS_AT_ONE = prove
 (`!(r:A ring) P w.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     open_in (adic_completion_field_topology r P) w /\
     ring_1(fraction_ring(adic_completion_ring r P)) IN w
     ==> ?n. higher_units_at r P n SUBSET w`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `w:adic_number->bool`;
                 `ring_1(fraction_ring(adic_completion_ring (r:A ring) P))`]
    ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `t:adic_number` THEN
  REWRITE_TAC[higher_units_at; principal_units; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1)) THEN
  ASM_SMT_TAC[IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER;
    RING_1; RING_NEG_SUB; IN_RING_IDEAL_NEG; RING_IDEAL_IDEAL_POW]);;

let IDELE_TOPOLOGY_NEIGHBOURHOOD = prove
 (`!(k:A ring)
    (v:adele->bool).
        number_field k /\ open_in (idele_topology k) v /\
        ring_1(adele_ring k) IN v
        ==> ?(w:((A->complex)->complex)->bool) (n:(A->bool)->num).
              open_in (infinite_idele_topology k) w /\
              ring_1(infinite_adele_ring k) IN w /\
              FINITE {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}) /\ ~(n P = 0)} /\
              !x. x IN group_carrier(unit_group(adele_ring k)) /\
                  FST x IN w /\
                  (!P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})
                       ==> SND x P IN
                           higher_units_at (ring_of_integers k) P (n P))
                  ==> x IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_DEDEKIND_0) THEN
  UNDISCH_TAC `open_in (idele_topology k) (v:adele->bool)` THEN
  REWRITE_TAC[idele_topology; OPEN_IN_PROD_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_1(infinite_adele_ring(k:A ring))`;
    `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A->complex)->complex)->bool`
   (X_CHOOSE_THEN `vf:finite_adele->bool` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC
   `open_in (finite_idele_topology (ring_of_integers k))
     (vf:finite_adele->bool)` THEN
  REWRITE_TAC[finite_idele_topology] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_INTEGRAL_UNITS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bv:(A->bool)->adic_number->bool`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. ?m. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> higher_units_at (ring_of_integers k) P m SUBSET
                (bv:(A->bool)->adic_number->bool) P` MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0(k:A ring)})` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `open_in (subtopology
               (adic_completion_field_topology (ring_of_integers k) P)
               {x | ring_unit (fraction_ring(adic_completion_ring
                                (ring_of_integers k) P)) x})
              ((bv:(A->bool)->adic_number->bool) P) /\
      ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)) IN
      bv P`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        UNDISCH_TAC
         `ring_1(finite_adele_ring(ring_of_integers k)) IN
          cartesian_product
           {P | prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0(k:A ring)})}
           (bv:(A->bool)->adic_number->bool)` THEN
        ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
          IN_ELIM_THM]];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY; LEFT_AND_EXISTS_THM;
                LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `t:adic_number->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `t:adic_number->bool`] HIGHER_UNITS_AT_BASIS_AT_ONE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    ASM_SMT_TAC[HIGHER_UNITS_AT_SUBGROUP; subgroup_of; UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:(A->bool)->num` THEN DISCH_THEN(LABEL_TAC "m") THEN
  EXISTS_TAC `w:((A->complex)->complex)->bool` THEN
  EXISTS_TAC
   `\P:A->bool. if ~((bv:(A->bool)->adic_number
                        ->bool) P =
                     {y | ring_unit
                           (subring_generated
                             (fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P))
                             (IMAGE (ring_fractionate
                                       (adic_completion_ring
                                         (ring_of_integers k) P)
                                       {a | ring_regular
                                             (adic_completion_ring
                                               (ring_of_integers k) P) a})
                                    (ring_carrier(adic_completion_ring
                                                   (ring_of_integers k) P))))
                           y})
                then m P else 0` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->complex)->complex`; `b:finite_adele`] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu"))) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_unit (finite_adele_ring(ring_of_integers k)) (b:finite_adele)` THEN
    ASM_SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
    RING_MONOMORPHISM_UNITS_IMAGE; FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
    higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP]);;

(* A local copy of OPEN_IN_HIGHER_UNITS_AT of cft_descent.ml (not in the needs
   of this file). *)
let
  ADIC_COMPLETION_LOCALLY_CONSTANT_UNITS_INVARIANT_ADIC_HIGHER_UNITS_OPEN_IN_UNITS
  = prove
 (`!(r:A ring) P n.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
     ==> open_in
          (subtopology (adic_completion_field_topology r P)
            {x | ring_unit (fraction_ring(adic_completion_ring r P)) x})
          (higher_units_at r P n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC
   `unit_group(fraction_ring(adic_completion_ring (r:A ring) P))` THEN
  EXISTS_TAC
   `{x | ring_unit (fraction_ring(adic_completion_ring (r:A ring) P)) x}
    INTER
    {y | y IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
         (y = ring_1(fraction_ring(adic_completion_ring r P)) \/
          &((n:num) + 1) <=
          dedekind_valuation
           (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
           (ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a})
           (ideal_generated (adic_completion_ring r P)
             (IMAGE (adic_completion_ring_map r P) P))
           (ring_sub (fraction_ring(adic_completion_ring r P))
             (ring_1(fraction_ring(adic_completion_ring r P))) y))}` THEN
  ASM_REWRITE_TAC[HIGHER_UNITS_AT_SUBGROUP] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_SUBTOPOLOGY_INTER_OPEN; ADIC_COMPLETION_FIELD_VALUATION_BALL;
      RING_1];
    REWRITE_TAC[UNIT_GROUP; IN_INTER; IN_ELIM_THM; RING_UNIT_1; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `y:adic_number` THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[HIGHER_UNITS_AT_SUBGROUP; subgroup_of; UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
      {a | ring_regular (adic_completion_ring r P) a}`;
    `ideal_generated (adic_completion_ring (r:A ring) P)
      (IMAGE (adic_completion_ring_map r P) P)`;
    `(n:num) + 1`] DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_sub (fraction_ring(adic_completion_ring (r:A ring) P))
     (ring_1(fraction_ring(adic_completion_ring r P))) y` o
   GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->A->bool`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[higher_units_at; IN_IMAGE] THEN
  EXISTS_TAC `ring_sub (adic_completion_ring (r:A ring) P)
               (ring_1(adic_completion_ring r P)) z` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; RING_RULE `ring_sub r x (ring_sub r x y) = y:B`];
    ALL_TAC] THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(z:num->A->bool) IN
      ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`adic_completion_ring (r:A ring) P`;
        `ideal_generated (adic_completion_ring (r:A ring) P)
          (IMAGE (adic_completion_ring_map r P) P)`;
        `1:num`; `(n:num) + 1`] IDEAL_POW_ANTIMONO) THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[DVR; LOCAL_RING_MAXIMAL_IDEAL_NONUNITS; IN_JACOBSON_RADICAL;
      JACOBSON_RADICAL_LOCAL_RING; RING_1; RING_MUL_RID];
    ASM_SIMP_TAC[RING_1; RING_RULE
      `ring_sub r (ring_sub r x y) x = ring_neg r y:B`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) P`;
      `ideal_generated (adic_completion_ring (r:A ring) P)
        (IMAGE (adic_completion_ring_map r P) P)`;
      `n:num`; `(n:num) + 1`] IDEAL_POW_ANTIMONO) THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL]]);;

let HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS_LEMMA_LC_HOM = prove
 (`!(k:A ring)
    (chi:adele->complex) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        group_homomorphism
         (unit_group(adele_ring k),unit_group complex_ring)
                           chi
        ==> group_homomorphism
             (unit_group(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)),
              unit_group complex_ring)
             (hecke_local_character k chi P)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[hecke_local_character] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:adic_number` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
      RING_UNIT_FINITE_ADELE_RING; RING_OF_INTEGERS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      ASM_SMT_TAC[FINITE_SING; RESTRICTION;
        RING_UNIT_1; SUBRING_GENERATED]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:adic_number`; `d:adic_number`] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
    RING_OF_INTEGERS] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_1]);;

let HECKE_LOCAL_CHARACTER_HOMOMORPHISM = prove
 (`!(k:A ring)
    (chi:adele->complex) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_character k chi
        ==> group_homomorphism
             (unit_group(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)),
              unit_group complex_ring)
             (hecke_local_character k chi P)`,
  ASM_SMT_TAC[hecke_character; HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS_LEMMA_LC_HOM]);;

let UNIFORMIZER_IDELE_FINITE_ADELE_VALUATION = prove
 (`!(k:A ring) P Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) Q
              (SND(uniformizer_idele k P)) =
            if Q = P then &1 else &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`] DEDEKIND_VALUATION_UNIFORMIZER) THEN
  ASM_SIMP_TAC[I_THM; RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[uniformizer_idele] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN ASM_CASES_TAC `Q:A->bool = P` THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `w:A`] FINITE_ADELE_VALUATION_MAP) THEN
    ASM_SIMP_TAC[finite_adele_valuation; RING_OF_INTEGERS; RESTRICTION;
                    IN_ELIM_THM; RING_OF_INTEGERS_FRACTION_FIELD] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`]
      FINITE_ADELE_VALUATION_1) THEN
    ASM_SIMP_TAC[finite_adele_valuation; FINITE_ADELE_RING;
                    RING_OF_INTEGERS; RESTRICTION; RING_OF_INTEGERS_FRACTION_FIELD]]);;

let IDELE_NORM_UNIFORMIZER_IDELE = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> idele_norm k (uniformizer_idele k P) =
            inv(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_norm] THEN
  SUBGOAL_THEN
   `infinite_idele_norm (k:A ring) (FST(uniformizer_idele k P)) = &1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[uniformizer_idele; infinite_idele_norm; INFINITE_ADELE_RING;
      PRODUCT_EQ_1; RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_NUM];
    REWRITE_TAC[REAL_MUL_LID]] THEN
  MATCH_MP_TAC FINITE_IDELE_NORM_UNIFORMIZER THEN
  ASM_SIMP_TAC[UNIFORMIZER_IDELE_FINITE_ADELE_VALUATION; RING_OF_INTEGERS]);;

let HECKE_ADMITS_MODULUS_MONO = prove
 (`!(k:A ring)
    (chi:adele->complex) m m'.
        number_field k /\
        ring_ideal (ring_of_integers k) m /\
        ring_ideal (ring_of_integers k) m' /\ ~(m' = {ring_0 k}) /\
        m' SUBSET m /\ hecke_admits_modulus k chi m
        ==> hecke_admits_modulus k chi m'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_admits_modulus] THEN STRIP_TAC THEN
  X_GEN_TAC `u:adele`
  THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m:A->bool = {ring_0 k})` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  UNDISCH_TAC `idele_adjuster k (m':A->bool) u (ring_1 k)` THEN
  ASM_REWRITE_TAC[idele_adjuster] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(INT_ARITH `a:int <= b ==> b <= x ==> a <= x`) THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m':A->bool`; `m:A->bool`]
    DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_MESON_TAC[]);;

let HECKE_CHARACTER_EXISTS_ADMITS_MODULUS = prove
 (`!(k:A ring)
    (chi:adele->complex).
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi
        ==> ?(m:A->bool). ring_ideal (ring_of_integers k) m /\
                          ~(m = {ring_0 k}) /\
                          hecke_admits_modulus k chi m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_DEDEKIND_0) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{x | x IN topspace(idele_topology k) /\
          (chi:adele->complex) x
          IN ball(Cx(&1),&1)}`] IDELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN; OPEN_BALL];
      ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY; RING_UNIT_1] THEN
      ASM_SMT_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING; UNIT_GROUP;
        CENTRE_IN_BALL]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A->complex)->complex)->bool`
   (X_CHOOSE_THEN `n:(A->bool)->num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `bx = {x:adele |
          x IN group_carrier(unit_group(adele_ring k)) /\
          FST x = ring_1(infinite_adele_ring k) /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> SND x P IN higher_units_at (ring_of_integers k) P
                               ((n:(A->bool)->num) P)}` THEN
  SUBGOAL_THEN `bx subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism (unit_group(adele_ring k),
                          unit_group(infinite_adele_ring(k:A ring))) FST`
    MP_TAC THENL
     [ASM_SMT_TAC[adele_ring; GROUP_HOMOMORPHISM_UNIT_GROUP;
       RING_HOMOMORPHISM_FST];
      REWRITE_TAC[group_homomorphism] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> group_homomorphism
               (unit_group(adele_ring k),
                unit_group(fraction_ring(adic_completion_ring
                             (ring_of_integers(k:A ring)) P)))
               (\x:adele.
                   SND x P)`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
        IN_ELIM_THM; FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
        PROD_RING; RING_UNIT_FINITE_ADELE_RING; FINITE_ADELE_RING;
        cartesian_product; RESTRICTION];
      REWRITE_TAC[group_homomorphism] THEN DISCH_TAC] THEN
    MP_TAC(GEN `P:A->bool` (ISPECL
     [`ring_of_integers(k:A ring)`; `P:A->bool`; `(n:(A->bool)->num) P`]
     HIGHER_UNITS_AT_SUBGROUP)) THEN
    REWRITE_TAC[subgroup_of] THEN DISCH_TAC THEN
    EXPAND_TAC "bx" THEN ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; GROUP_ID; GROUP_INV;
      GROUP_MUL] THEN
    REWRITE_TAC[UNIT_GROUP; RING_INV_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN bx ==> (chi:adele->complex) u = Cx(&1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE (chi:adele->complex) bx = {Cx(&1)}` MP_TAC THENL
     [MATCH_MP_TAC COMPLEX_NO_SMALL_SUBGROUPS THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE];
        EXPAND_TAC "bx" THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[IN_BALL; DIST_SYM; dist]];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `n:(A->bool)->num`]
    DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[hecke_admits_modulus] THEN
  X_GEN_TAC `u:adele` THEN
  ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE;
    NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXPAND_TAC "bx" THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_SMT_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION; IDEAL_VALUATION_EQ_0;
    idele_adjuster; IDELE_ADJUSTER_DIV_ONE]);;

let HECKE_ADMITS_MODULUS_LOCAL = prove
 (`!(k:A ring)
    (chi:adele->complex)
    (m:A->bool) P t.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_admits_modulus k chi m /\
        t IN higher_units_at (ring_of_integers k) P 0 /\
        (m SUBSET P
         ==> t IN higher_units_at (ring_of_integers k) P
                   (if m = {ring_0 k} then 0
                    else ideal_valuation (ring_of_integers k) P m))
        ==> hecke_local_character k chi P t = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_DEDEKIND_0) THEN
  REWRITE_TAC[hecke_local_character] THEN
  ABBREV_TAC
   `y = RESTRICTION {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                         ~(Q = {ring_0 k})}
         (\Q. if Q = P then (t:adic_number)
              else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) Q)))` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> (y:finite_adele) Q =
            if Q = P then t
            else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) Q))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (t:adic_number)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (ring_1(infinite_adele_ring k), (y:finite_adele))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
                RING_UNIT_FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    EXPAND_TAC "y" THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RING_UNIT_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      ASM_SMT_TAC[FINITE_SING; RING_UNIT_1; SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> (y:finite_adele) Q IN
            higher_units_at (ring_of_integers k) Q 0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HIGHER_UNITS_AT_SUBGROUP; subgroup_of; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k)) (y:finite_adele)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) Q
              (y:finite_adele) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [hecke_admits_modulus]) THEN
  ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM;
    FINITE_UNIT_IDELES_OUTSIDE] THEN
  REWRITE_TAC[idele_adjuster] THEN
  SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; RING_1; ASSUME `number_field(k:A ring)`;
    ASSUME `ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              (y:finite_adele))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL];
    ASM_SMT_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION];
    ASM_SIMP_TAC[real_embeddings; IN_ELIM_THM; INFINITE_ADELE_RING; RESTRICTION;
      RE_CX; REAL_LT_01]]);;

let HECKE_ADMITS_MODULUS_UNRAMIFIED = prove
 (`!(k:A ring)
    (chi:adele->complex)
    (m:A->bool) P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_admits_modulus k chi m /\ ~(m SUBSET P)
        ==> hecke_unramified_at k chi P`,
  ASM_SMT_TAC[hecke_unramified_at; HECKE_ADMITS_MODULUS_LOCAL]);;

let HECKE_CHARACTER_FINITELY_RAMIFIED = prove
 (`!(k:A ring)
    (chi:adele->complex).
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~hecke_unramified_at k chi P}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `m:A->bool`]
    DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  ASM_SMT_TAC[HECKE_ADMITS_MODULUS_UNRAMIFIED]);;

let RING_UNIT_SUBRING_GENERATED_1 = prove
 (`!r (s:A->bool). ring_unit (subring_generated r s) (ring_1 r)`,
  ASM_SMT_TAC[RING_UNIT_1; SUBRING_GENERATED]);;

let UNIT_IDELES_OUTSIDE_SPLIT_LEMMA3 = prove
 (`!(r:A ring) S x.
      (ring_unit (finite_adele_ring r) x /\
       x IN finite_unit_ideles_outside r S <=>
       x IN finite_unit_ideles_outside r S) /\
      (!p. ring_unit (finite_adele_ring r) x /\
           x IN finite_unit_ideles_outside r S /\ p <=>
           x IN finite_unit_ideles_outside r S /\ p)`,
  REWRITE_TAC[finite_unit_ideles_outside; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let UNIT_IDELES_OUTSIDE_SPLIT = prove
 (`!(k:A ring) u F.
        number_field k /\ u IN unit_ideles_outside k {}
        ==> (FST u,
             RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})}
              (\P. if P IN F
                   then ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P))
                   else SND u P)) IN unit_ideles_outside k {} /\
            (ring_1(infinite_adele_ring k),
             RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})}
              (\P. if P IN F then SND u P
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P))))
            IN unit_ideles_outside k {} /\
            ring_mul (adele_ring k)
             (FST u,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN F
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND u P))
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN F then SND u P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) =
            u`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a:(A->complex)->complex`; `b:finite_adele`;
    `fs:(A->bool)->bool`] THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING;
    PROD_RING; PAIR_EQ; RING_UNIT_1; GSYM CONJ_ASSOC;
    UNIT_IDELES_OUTSIDE_SPLIT_LEMMA3] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_DEDEKIND_0) THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_TAC
   `b IN finite_unit_ideles_outside (ring_of_integers(k:A ring)) {}` THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS; FINITE_EMPTY;
               NOT_IN_EMPTY; RESTRICTION_IN_CARTESIAN_PRODUCT;
               FINITE_ADELE_RING] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THEN (TRY(GEN_REWRITE_TAC I [FUN_EQ_THM]) THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})` THENL
   [ASM_SMT_TAC[RING_MUL_LID; RING_MUL_RID; RING_UNIT_IN_CARRIER; RING_UNIT_1;
     RING_UNIT_SUBRING_GENERATED_1];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]));;

let UNIT_IDELES_OUTSIDE_IMP_RING_UNIT = prove
 (`!(k:A ring) x.
      x IN unit_ideles_outside k {} ==> ring_unit (adele_ring k) x`,
  SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]);;

let HECKE_UNRAMIFIED_FINITE_SUPPORT = prove
 (`!(k:A ring)
    (chi:adele->complex)
    F w.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        FINITE F /\
        (!P. P IN F
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 hecke_unramified_at k chi P) /\
        w IN unit_ideles_outside k {} /\
        FST w = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN F)
             ==> SND w P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi w = Cx(&1)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `chi:adele->complex`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_DEDEKIND_0) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(A->complex)->complex`; `b:finite_adele`] THEN
    ASM_REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring;
                    RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
                    IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(A->complex)->complex, b:finite_adele) = ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; PAIR_EQ] THEN
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    ASSUME_TAC(MP ih (CONJUNCT2 th)) THEN STRIP_ASSUME_TAC th)) THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->complex)->complex`; `b:finite_adele`] THEN
  REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(b:finite_adele) IN finite_unit_ideles_outside (ring_of_integers k) {}`
  MP_TAC THENL
   [UNDISCH_TAC
     `(ring_1(infinite_adele_ring k),
       b:finite_adele) IN
      unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_local_character k chi Q ((b:finite_adele) Q) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_unramified_at]) THEN
    ASM_SIMP_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_1(infinite_adele_ring(k:A ring)), b:finite_adele)`;
    `{Q:A->bool}`] UNIT_IDELES_OUTSIDE_SPLIT) THEN
  ASM_SIMP_TAC[IN_SING] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_IMP_RING_UNIT; GSYM hecke_local_character;
    COMPLEX_MUL_RID] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL = prove
 (`!(k:A ring)
    (chi:adele->complex)
    S u.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        continuous_map (idele_topology k,euclidean) chi /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> hecke_unramified_at k chi P) /\
        u IN unit_ideles_outside k {} /\
        FST u = ring_1(infinite_adele_ring k) /\
        (!P. P IN S /\ prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 k})
             ==> SND u P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi u = Cx(&1)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `chi:adele->complex`;
    `ss:(A->bool)->bool`; `a:(A->complex)->complex`; `b:finite_adele`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `a = ring_1(infinite_adele_ring(k:A ring))` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC_ALL HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_DEDEKIND_0) THEN
  SUBGOAL_THEN
   `!a' (y:finite_adele) P.
        (a',y) IN unit_ideles_outside k {} /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P y = &0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE;
      NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fs. FINITE fs /\
         (!P. P IN fs
              ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN ss)) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              (m:A->bool) SUBSET P /\ ~(P IN ss)
              ==> P IN fs)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           (m:A->bool) SUBSET P /\ ~(P IN ss)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `m:A->bool`]
      DEDEKIND_IDEAL_FACTORIZATION) THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_1(infinite_adele_ring(k:A ring)), b:finite_adele)`;
    `fs:(A->bool)->bool`] UNIT_IDELES_OUTSIDE_SPLIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!x y. x IN unit_ideles_outside (k:A ring) {} /\
          y IN unit_ideles_outside k {} /\
          chi x = Cx(&1) /\ chi y = Cx(&1)
          ==> chi(ring_mul (adele_ring k) x y) = Cx(&1)`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
       (chi:adele->complex)` THEN
    ASM_SIMP_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING; UNIT_GROUP;
      IN_ELIM_THM; UNIT_IDELES_OUTSIDE_IMP_RING_UNIT; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_admits_modulus]) THEN
    REWRITE_TAC[] THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[idele_adjuster; IDELE_ADJUSTER_DIV_ONE;
      UNIT_IDELES_OUTSIDE_IMP_RING_UNIT; RING_1] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      DISJ1_TAC THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[real_embeddings; IN_ELIM_THM; INFINITE_ADELE_RING;
        RESTRICTION; RE_CX; REAL_LT_01]];
    MATCH_MP_TAC HECKE_UNRAMIFIED_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `fs:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RESTRICTION]]);;

(* UNIT_IDELE_SPLIT_AT_PLACES: a unit idele u is the product of its cut      *)
(* along fs (components 1 on fs) and its fs-part (1 at infinity and off      *)
(* fs), both unit ideles. The ring_unit (adele_ring k) form of               *)
(* UNIT_IDELES_OUTSIDE_SPLIT (there u IN unit_ideles_outside k {}), proved   *)
(* directly.                                                                 *)

let UNIT_IDELE_SPLIT_AT_PLACES = prove
 (`!(k:A ring) u fs.
        number_field k /\ ring_unit (adele_ring k) u
        ==> ring_unit (adele_ring k)
             (FST u,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND u P)) /\
            ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs then SND u P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) /\
            ring_mul (adele_ring k)
             (FST u,
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs
                    then ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                    else SND u P))
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})}
               (\P. if P IN fs then SND u P
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P)))) =
            u`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a:(A->complex)->complex`; `b:finite_adele`;
    `fs:(A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; PROD_RING; PAIR_EQ;
              RING_UNIT_1] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_TAC
   `ring_unit (finite_adele_ring(ring_of_integers k)) (b:finite_adele)` THEN
  ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING;
    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
                  FINITE_ADELE_RING] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET) th)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})` THEN
    ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_UNIT_SUBRING_GENERATED_1] THEN ASM_SMT_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k})` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[RING_MUL_LID; RING_MUL_RID; RING_UNIT_IN_CARRIER];
      ASM_SMT_TAC[]];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* The uniformizer idele at a nonzero prime P is a unit idele with infinite  *)
(* part 1, valuation 1 at P and 0 at the other nonzero primes. The statement *)
(* of UNIFORMIZER_IDELE_VALUATION (FLT/cft_descent.ml, which is loaded       *)
(* after this file); the valuations are                                      *)
(* UNIFORMIZER_IDELE_FINITE_ADELE_VALUATION.                                 *)
(* ------------------------------------------------------------------------- *)

let HCA_UNIFORMIZER_IDELE_VALUATION = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k) /\
            !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                ==> finite_adele_valuation (ring_of_integers k) Q
                      (SND(uniformizer_idele k P)) =
                    if Q = P then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[UNIFORMIZER_IDELE_FINITE_ADELE_VALUATION] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`] DEDEKIND_VALUATION_UNIFORMIZER) THEN
  ASM_SIMP_TAC[I_THM; RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[uniformizer_idele] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `adele_map k (w:A)`; `{P:A->bool}`]
    UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
    adele_map; IN_SING]);;

let HECKE_ADMITS_MODULUS_CONDUCTOR = prove
 (`!(k:A ring)
    (chi:adele->complex)
    (m:A->bool) P.
        number_field k /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_admits_modulus k chi m
        ==> (!t. t IN higher_units_at (ring_of_integers k) P
                       (ideal_valuation (ring_of_integers k) P m)
                 ==> hecke_local_character k chi P t = Cx(&1)) /\
            local_character_conductor (ring_of_integers k) P
             (hecke_local_character k chi P) <=
            ideal_valuation (ring_of_integers k) P m /\
            (!t. t IN higher_units_at (ring_of_integers k) P
                       (local_character_conductor (ring_of_integers k) P
                         (hecke_local_character k chi P))
                 ==> hecke_local_character k chi P t = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN higher_units_at (ring_of_integers k) P
               (ideal_valuation (ring_of_integers k) P m)
        ==> hecke_local_character k
             (chi:adele->complex)
             P t = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_ADMITS_MODULUS_LOCAL THEN
    EXISTS_TAC `m:A->bool` THEN ASM_SMT_TAC[HIGHER_UNITS_AT_ANTIMONO];
    ALL_TAC] THEN
  ASM_SMT_TAC[local_character_conductor; MINIMAL]);;

(* ------------------------------------------------------------------------- *)
(* chi unramified at P has conductor exponent 0 (chi = 1 on U_P^(0) and      *)
(* local_character_conductor = 0), then the exponent alone.                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_UNRAMIFIED_AT_CONDUCTOR_ZERO = prove
 (`!(k:A ring)
    (chi:adele->complex)
    (P:A->bool).
        hecke_unramified_at k chi P
        ==> (!t. t IN higher_units_at (ring_of_integers k) P 0
                 ==> hecke_local_character k chi P t = Cx(&1)) /\
            local_character_conductor (ring_of_integers k) P
             (hecke_local_character k chi P) = 0`,
  ASM_SMT_TAC[hecke_unramified_at; local_character_conductor; MINIMAL]);;

let LOCAL_CHARACTER_CONDUCTOR_EQ_ZERO_OF_HECKE_UNRAMIFIED = prove
 (`!(k:A ring)
    (chi:adele->complex)
    (P:A->bool).
        hecke_unramified_at k chi P
        ==> local_character_conductor (ring_of_integers k) P
             (hecke_local_character k chi P) = 0`,
  SIMP_TAC[HECKE_UNRAMIFIED_AT_CONDUCTOR_ZERO]);;
