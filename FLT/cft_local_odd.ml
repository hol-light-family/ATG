(* ========================================================================= *)
(* Local compatibility of the idelic Artin map with inertia.                 *)
(*                                                                           *)
(* INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS: for an abelian         *)
(* extension l/k of number fields, a map art with the interface of           *)
(* IDELIC_ARTIN_MAP_ABELIAN (FLT/cft_artin.ml), a nonzero prime P of k and   *)
(* a prime Q of l above P, kp the completion of k at P, up its units of      *)
(* valuation 0 and jp the map sending c to the idele with c at P and 1       *)
(* elsewhere, the inertia group at Q lies in IMAGE (art o jp) up. Route: the *)
(* reduction INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_OF_CYCLIC     *)
(* (FLT/cft_local.ml) leaves its antecedent CYC, and conjunct (3) of         *)
(* DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE (FLT/localunitnorm.ml),  *)
(* for cyclic extensions of any degree, gives IMAGE (art' o                  *)
(* jp) up = the inertia group at each prime W' of l' above P.                *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 34 theorems of this file are kept.  *)

needs "FLT/cft_local.ml";;
needs "FLT/localunitnorm.ml";;

let INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
   (art:adele->B->B)
   (P:A->bool) (Q:B->bool)
   (kp:adic_number ring)
   (up:adic_number->bool)
   (jp:adic_number->
       adele).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
         art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        up = {c | ring_unit kp c /\
                  dedekind_valuation
                   (adic_completion_ring (ring_of_integers k) P,kp)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers k) P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P))
                   c = &0} /\
        jp = (\c. (ring_1(infinite_adele_ring k),
                   RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                    ~(Q = {ring_0 k})}
                    (\Q. if Q = P then c
                         else ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) Q)))))
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) SUBSET
            IMAGE (art o jp) up`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC
   (SPEC_ALL INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS_OF_CYCLIC) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':B ring`; `h':A->B`; `art':adele->B->B`;
    `P:A->bool`; `W':B->bool`; `kp:adic_number ring`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l':B ring))
                                        (W':B->bool))`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l':B ring))
      (h':A->B) (P:A->bool) (W':B->bool)`; `up:adic_number->bool`;
    `jp:adic_number-> adele`]
   DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local norm index bound for abelian extensions: at most |D_Q| unit     *)
(* classes of K_P modulo the norms of L_Q.                                   *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_GROUP_COSET_REPRESENTATIVES_HAS_SIZE = prove
 (`!(G:A group) N n.
        N normal_subgroup_of G /\
        group_carrier(quotient_group G N) HAS_SIZE n
        ==> ?cs. FINITE cs /\ CARD cs <= n /\ cs SUBSET group_carrier G /\
                 !a. a IN group_carrier G
                     ==> ?c y. c IN cs /\ y IN N /\ a = group_mul G y c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; HAS_SIZE])) THEN
  EXISTS_TAC `IMAGE (\X:A->bool. @c. c IN X)
                {right_coset G N x |x| x IN group_carrier G}` THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> ?m. m IN N /\ (@c. c IN right_coset G N x) = group_mul G m x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RIGHT_COSET_SELF; RIGHT_COSET_AS_IMAGE; IN_IMAGE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SMT_TAC[CARD_IMAGE_LE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[GROUP_MUL; subgroup_of];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`(@c. c IN right_coset G N a):A`; `group_inv G (m:A)`] THEN
    ASM_SMT_TAC[IN_IMAGE; subgroup_of; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
      GROUP_MUL_LID]]);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_CYCLIC =
  let vl_kp = `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (P:A->bool))` in
  let vl_lw = `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      (Q:B->bool))` in
  let vl_hw = `adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring))
                 (h:A->B) P Q` in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) P Q.
          number_field (k:A ring) /\ number_field (l:B ring) /\
              ring_homomorphism(k,l) (h:A->B) /\
          galois_extension(k,l) h /\
          prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) (Q:B->bool) /\ IMAGE h P SUBSET Q /\
          cyclic_group(decomposition_group(k,l) h Q)
          ==> ?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,l) h Q)) /\
               (!c. c IN cs ==> ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) c) /\
               !a. ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) a
                   ==> ?c b. c IN cs /\
                             b IN ring_carrier
                                 (fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)) /\
                             ring_mul (fraction_ring(adic_completion_ring
                                 (ring_of_integers l) Q))
                              (ring_product (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) Q))
                                (group_carrier(decomposition_group(k,l) h Q))
                                (\f. adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                        Q Q b))
                              (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P Q c)
                                    =
                             adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h P Q a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC o
      REWRITE_RULE[cyclic_group]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_COMPLETION_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
                MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [vl_kp; vl_lw; vl_hw] ALGEBRA_NORM_UNIT_IMAGE_NORMAL_SUBGROUP)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                   `t:B->B`; vl_kp; vl_lw; vl_hw]
      DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th2 -> FIRST_X_ASSUM(fun th1 ->
      MP_TAC(MATCH_MP QUOTIENT_GROUP_COSET_REPRESENTATIVES_HAS_SIZE (CONJ th1
          th2)))) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:adic_number->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cs:adic_number->bool` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:adic_number` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:adic_number`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:adic_number`
     (X_CHOOSE_THEN `y:adic_number` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:adic_number_b` STRIP_ASSUME_TAC)
     ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`c:adic_number`; `b:adic_number_b`] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                   `b:adic_number_b`]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [vl_kp; vl_lw; vl_hw] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_UNIT_IN_CARRIER;
                                      ALGEBRA_TRACE_NORM_IN_CARRIER]));;

let DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) Q H1.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        H1 subgroup_of decomposition_group(k,l) h Q
        ==> number_field(subfield_generated l (fixed_field l H1)) /\
            ring_homomorphism(k,subfield_generated l (fixed_field l H1)) h /\
            ring_homomorphism(subfield_generated l (fixed_field l H1),l) I /\
            galois_extension(k,subfield_generated l (fixed_field l H1)) h /\
            abelian_group(galois_group(k,subfield_generated l (fixed_field l
                H1)) h) /\
            galois_extension(subfield_generated l (fixed_field l H1),l) I /\
            group_carrier(galois_group(subfield_generated l (fixed_field l
                H1),l) I) = H1`,
  ASM_SMT_TAC[decomposition_group; SUBGROUP_OF_SUBGROUP_GENERATED_REV;
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) P Q H1.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q
          ==> prime_ideal (ring_of_integers (subfield_generated (l:B ring)
              (fixed_field l (H1:(B->B)->bool)))) {y | y IN
                  ring_carrier(ring_of_integers (subfield_generated (l:B ring)
                      (fixed_field l (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)}
                          /\ ~({y | y IN ring_carrier(ring_of_integers
                              (subfield_generated (l:B ring) (fixed_field l
                                  (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)} =
                                      {ring_0 (subfield_generated (l:B ring)
                                        (fixed_field l (H1:(B->B)->bool)))}) /\
              IMAGE h P SUBSET {y | y IN ring_carrier(ring_of_integers
                  (subfield_generated (l:B ring) (fixed_field l
                      (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)} /\ IMAGE I {y
                          | y IN ring_carrier(ring_of_integers
                              (subfield_generated (l:B ring) (fixed_field l
                                  (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)}
                                      SUBSET Q /\
              group_carrier(decomposition_group((subfield_generated (l:B ring)
                  (fixed_field l (H1:(B->B)->bool))),l) I Q) = H1 /\
              CARD(group_carrier(decomposition_group(k,(subfield_generated (l:B
                  ring) (fixed_field l (H1:(B->B)->bool)))) h {y | y IN
                      ring_carrier(ring_of_integers (subfield_generated (l:B
                          ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN
                              (Q:B->bool)})) * CARD H1 =
              CARD(group_carrier(decomposition_group(k,l) h Q))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
        `H1:(B->B)->bool`] DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(H1:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h /\
      finite_extension(k,l) h`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[decomposition_group; SUBGROUP_OF_SUBGROUP_GENERATED_REV;
                    NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H1:(B->B)->bool`]
        GALOIS_GROUP_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
        (H1:(B->B)->bool)`;
                   `P:A->bool`; `Q:B->bool`]
                       NUMBER_FIELD_PRIME_IDEAL_INTERMEDIATE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN `{y | y IN ring_carrier(ring_of_integers (subfield_generated
        (l:B ring) (fixed_field l (H1:(B->B)->bool)))) /\ I y IN (Q:B->bool)} =
            Q INTER fixed_field l H1` SUBST1_TAC THENL
     [REWRITE_TAC[I_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 (subfield_generated (l:B ring) (fixed_field l
        (H1:(B->B)->bool))) = ring_0(l:B ring)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; I_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IMAGE_I; INTER_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A
          ring,l:B ring) h Q` THEN
      REWRITE_TAC[subgroup_of; DECOMPOSITION_GROUP] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q:B->bool = {ring_0 l})` ASSUME_TAC THENL
     [ASM_MESON_TAC[NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO;
                    NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
        (H1:(B->B)->bool)`]
      GALOIS_GROUP_RESTRICTION) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field (l:B ring)
        (H1:(B->B)->bool)`]
      NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `l:B ring`; `h:A->B`; `I:B->B`;
      `\(f:B->B) (x:B). if x IN fixed_field l (H1:(B->B)->bool) then f x else
          x`; `Q:B->bool`]
      DECOMPOSITION_GROUP_RESTRICTION_ONTO) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism]))
          THEN
      SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `{y | y IN ring_carrier(ring_of_integers (subfield_generated
        (l:B ring) (fixed_field l (H1:(B->B)->bool)))) /\ y IN Q} = Q INTER
            fixed_field l H1`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN
    UNDISCH_TAC `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A ring,l:B
        ring) h Q` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "group_kernel"
          with _ -> false)) THEN
    ASM_REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
        subgroup_of; DECOMPOSITION_GROUP] THEN
    ASM SET_TAC[]);;

let DECOMPOSITION_SUBGROUP_FIXED_FIELD_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) P Q (g:B->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> cyclic_group(decomposition_group((subfield_generated (l:B ring)
            (fixed_field l
              (group_carrier(subgroup_generated (decomposition_group(k,l) h Q)
                  {g})))),l) I Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
    `group_carrier(subgroup_generated (decomposition_group(k:A ring,l:B ring)
        (h:A->B) (Q:B->bool)) {g:B->B})`]
    DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
  ASM_SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; GROUPS_EQ; decomposition_group;
    galois_group; SUBGROUP_GENERATED; CYCLIC_GROUP_GENERATED]);;

let LOCAL_NORM_DECOMPOSITION_PRODUCT_TOWER =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  let vl_q = `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B
      ring)
                                       (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}` in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool) (H1:(B->B)->bool)
       b.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
              l) Q))
          ==> ring_product (fraction_ring(adic_completion_ring (ring_of_integers
              l) Q))
                (group_carrier(decomposition_group(k,l) h Q))
                (\f. adic_completion_field_hom (ring_of_integers
                    l,ring_of_integers l) f Q Q b) =
              adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
                  h P Q
               (algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                  fraction_ring(adic_completion_ring
                    (ring_of_integers (subfield_generated l (fixed_field l H1)))
                    {y | y IN ring_carrier(ring_of_integers (subfield_generated
                        l (fixed_field l H1))) /\
                         I y IN Q}))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers (subfield_generated l
                       (fixed_field l H1))) h P
                   {y | y IN ring_carrier(ring_of_integers (subfield_generated l
                       (fixed_field l H1))) /\
                        I y IN Q})
                 (algebra_norm
                   (fraction_ring(adic_completion_ring
                      (ring_of_integers (subfield_generated l (fixed_field l
                          H1)))
                      {y | y IN ring_carrier(ring_of_integers
                          (subfield_generated l (fixed_field l H1))) /\
                           I y IN Q}),
                    fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                   (adic_completion_field_hom
                     (ring_of_integers (subfield_generated l (fixed_field l
                         H1)),ring_of_integers l) I
                     {y | y IN ring_carrier(ring_of_integers (subfield_generated
                         l (fixed_field l H1))) /\
                          I y IN Q} Q) b))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_COMPLETION_NORM_PRODUCT] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `l:B ring`; `h:A->B`; `I:B->B`;
                   `P:A->bool`; vl_q; `Q:B->bool`; `b:adic_number_b`]
      ADIC_COMPLETION_NORM_TOWER) THEN
    ASM_REWRITE_TAC[I_O_ID]);;

let LOCAL_NORM_DECOMPOSITION_PRODUCT_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool) a c b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        FINITE(group_carrier(decomposition_group(k,l) h Q)) /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P)) a
            /\
        c IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\
        b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            l) Q)) /\
        ring_mul (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (ring_product (fraction_ring(adic_completion_ring (ring_of_integers l)
              Q))
            (group_carrier(decomposition_group(k,l) h Q))
            (\f. adic_completion_field_hom (ring_of_integers l,ring_of_integers
                l) f Q Q b))
          (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
              Q c) =
        adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P Q
            a
        ==> ring_unit (fraction_ring(adic_completion_ring (ring_of_integers l)
            Q)) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER;
    RING_UNIT_HOMOMORPHIC_IMAGE; RING_UNIT_MUL_EQ; RING_PRODUCT;
    RING_UNIT_PRODUCT; DECOMPOSITION_GROUP; GROUP_ID;
    ADIC_COMPLETION_FIELD_HOM_I; DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let RING_MONOMORPHISM_MUL_EQ = prove
 (`!r r' (f:A->B). ring_monomorphism(r,r') f
     ==> !x y z. x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier
         r
                 ==> (ring_mul r' (f x) (f y) = f z <=> ring_mul r x y = z)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ring_monomorphism; RING_MUL]);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER_ELEMENT =
  let vl_m = `subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))`
      in
  let vl_q = `{y | y IN ring_carrier(ring_of_integers(subfield_generated (l:B
      ring)
                                       (fixed_field l (H1:(B->B)->bool)))) /\ I
                                        y IN (Q:B->bool)}` in
  let vl_ce_tm = `!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool)
      (H1:(B->B)->bool) a c1 b1 c2 b2.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          a IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
              k) P)) /\ c1 IN ring_carrier(fraction_ring(adic_completion_ring
                  (ring_of_integers k) P)) /\
          b1 IN ring_carrier(fraction_ring(adic_completion_ring
              (ring_of_integers (subfield_generated l (fixed_field l H1))) {y |
                  y IN ring_carrier(ring_of_integers (subfield_generated l
                      (fixed_field l H1))) /\ I y IN Q})) /\ c2 IN
                          ring_carrier(fraction_ring(adic_completion_ring
                              (ring_of_integers (subfield_generated l
                                  (fixed_field l H1))) {y | y IN
                                      ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q})) /\
          b2 IN ring_carrier(fraction_ring(adic_completion_ring
              (ring_of_integers l) Q))
          ==> ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
              (subfield_generated l (fixed_field l H1))) {y | y IN
                  ring_carrier(ring_of_integers (subfield_generated l
                      (fixed_field l H1))) /\ I y IN Q}))
               (ring_product (fraction_ring(adic_completion_ring
                   (ring_of_integers (subfield_generated l (fixed_field l H1)))
                       {y | y IN ring_carrier(ring_of_integers
                           (subfield_generated l (fixed_field l H1))) /\ I y IN
                               Q}))
        (group_carrier(decomposition_group(k,subfield_generated l (fixed_field l
            H1)) h {y | y IN ring_carrier(ring_of_integers (subfield_generated l
                (fixed_field l H1))) /\ I y IN Q}))
                 (\f. adic_completion_field_hom (ring_of_integers
                     (subfield_generated l (fixed_field l H1)),ring_of_integers
                         (subfield_generated l (fixed_field l H1))) f {y | y IN
                             ring_carrier(ring_of_integers (subfield_generated l
                                 (fixed_field l H1))) /\ I y IN Q} {y | y IN
                                     ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} b1))
               (adic_completion_field_hom (ring_of_integers k,ring_of_integers
                   (subfield_generated l (fixed_field l H1))) h P {y | y IN
                       ring_carrier(ring_of_integers (subfield_generated l
                           (fixed_field l H1))) /\ I y IN Q} c1) =
                               adic_completion_field_hom (ring_of_integers
                                   k,ring_of_integers (subfield_generated l
                                       (fixed_field l H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} a /\
              ring_mul (fraction_ring(adic_completion_ring (ring_of_integers l)
                  Q))
               (ring_product (fraction_ring(adic_completion_ring
                   (ring_of_integers l) Q))
                       (group_carrier(decomposition_group(subfield_generated l
                           (fixed_field l H1),l) I Q))
                 (\f. adic_completion_field_hom (ring_of_integers
                     l,ring_of_integers l) f Q Q b2))
               (adic_completion_field_hom (ring_of_integers (subfield_generated
                   l (fixed_field l H1)),ring_of_integers l) I {y | y IN
                       ring_carrier(ring_of_integers (subfield_generated l
                           (fixed_field l H1))) /\ I y IN Q} Q c2) =
                               adic_completion_field_hom (ring_of_integers
                                   (subfield_generated l (fixed_field l
                                       H1)),ring_of_integers l) I {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} Q b1
              ==> ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
                  l) Q))
                   (ring_product (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q))
                           (group_carrier(decomposition_group(k,l) h Q))
                     (\f. adic_completion_field_hom (ring_of_integers
                         l,ring_of_integers l) f Q Q b2))
                   (adic_completion_field_hom (ring_of_integers
                       k,ring_of_integers l) h P Q (ring_mul
                           (fraction_ring(adic_completion_ring (ring_of_integers
                               k) P)) c1
        (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers k)
            P),fraction_ring(adic_completion_ring (ring_of_integers
                (subfield_generated l (fixed_field l H1))) {y | y IN
                    ring_carrier(ring_of_integers (subfield_generated l
                        (fixed_field l H1))) /\ I y IN Q}))
                            (adic_completion_field_hom (ring_of_integers
                                k,ring_of_integers (subfield_generated l
                                    (fixed_field l H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q}) c2))) =
                                        adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers l)
                                        h P Q a` in
  let vl_ce_vars = fst(strip_forall vl_ce_tm) in
  let vl_b1 = el 8 vl_ce_vars and vl_b2 = el 10 vl_ce_vars in
  prove
   (vl_ce_tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `h:A->B`; `P:A->bool`; vl_q]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let mth = CONJUNCT1(CONJUNCT2(CONJUNCT2 th)) in
      ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_MUL_EQ mth) THEN
      ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM mth)) THEN
    MP_TAC(ISPECL [vl_m; `l:B ring`; `I:B->B`; vl_q; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_MUL_EQ o CONJUNCT1 o
        CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_MUL_EQ o CONJUNCT1 o
        CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; vl_m; `h:A->B`; `P:A->bool`; vl_q; vl_b1]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [vl_m; `l:B ring`; `I:B->B`; vl_q; `Q:B->bool`; vl_b2]
      NUMBER_FIELD_COMPLETION_NORM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
        `H1:(B->B)->bool`; vl_b2]
      LOCAL_NORM_DECOMPOSITION_PRODUCT_TOWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_MUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER; GSYM
        RING_MUL_ASSOC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER =
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (Q:B->bool) (H1:(B->B)->bool).
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
          H1 subgroup_of decomposition_group(k,l) h Q /\
          cyclic_group(decomposition_group(subfield_generated l (fixed_field l
              H1),l) I Q) /\
          (?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,subfield_generated l
                  (fixed_field l H1)) h {y | y IN ring_carrier(ring_of_integers
                      (subfield_generated l (fixed_field l H1))) /\ I y IN Q}))
                          /\
                (!c. c IN cs ==> ring_unit (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P)) c) /\
                !a. ring_unit (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P)) a
                    ==> ?c b. c IN cs /\ b IN ring_carrier
                        (fraction_ring(adic_completion_ring (ring_of_integers
                            (subfield_generated l (fixed_field l H1))) {y | y IN
                                ring_carrier(ring_of_integers
                                    (subfield_generated l (fixed_field l H1)))
                                        /\ I y IN Q})) /\
                              ring_mul (fraction_ring(adic_completion_ring
                                  (ring_of_integers (subfield_generated l
                                      (fixed_field l H1))) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q}))
                               (ring_product (fraction_ring(adic_completion_ring
                                   (ring_of_integers (subfield_generated l
                                       (fixed_field l H1))) {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q}))
        (group_carrier(decomposition_group(k,subfield_generated l (fixed_field l
            H1)) h {y | y IN ring_carrier(ring_of_integers (subfield_generated l
                (fixed_field l H1))) /\ I y IN Q}))
                                 (\f. adic_completion_field_hom
                                       (ring_of_integers (subfield_generated l
                                        (fixed_field l H1)),ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) f {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} b))
                               (adic_completion_field_hom (ring_of_integers
                                   k,ring_of_integers (subfield_generated l
                                       (fixed_field l H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} c) =
                                        adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) h P {y | y IN
                                        ring_carrier(ring_of_integers
                                        (subfield_generated l (fixed_field l
                                        H1))) /\ I y IN Q} a)
          ==> ?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,l) h Q)) /\
                   (!c. c IN cs ==> ring_unit
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                           P)) c) /\
                   !a. ring_unit (fraction_ring(adic_completion_ring
                       (ring_of_integers k) P)) a
                       ==> ?c b. c IN cs /\ b IN ring_carrier
                           (fraction_ring(adic_completion_ring (ring_of_integers
                               l) Q)) /\
                                 ring_mul (fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q))
                                  (ring_product
                                      (fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q))
                                        (group_carrier(decomposition_group(k,l)
                                        h Q))
                                    (\f. adic_completion_field_hom
                                          (ring_of_integers l,ring_of_integers
                                        l) f Q Q b))
                                  (adic_completion_field_hom (ring_of_integers
                                      k,ring_of_integers l) h P Q c) =
                                        adic_completion_field_hom
                                        (ring_of_integers k,ring_of_integers l)
                                        h P Q a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `m = subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))` THEN
    ABBREV_TAC
     `q = {y | y IN ring_carrier(ring_of_integers (m:B ring)) /\
               I y IN (Q:B->bool)}` THEN
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(decomposition_group(k:A ring,m:B ring) h q))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_DECOMPOSITION_INERTIA_GROUPS;
                    NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B ring`; `l:B ring`; `I:B->B`; `q:B->bool`; `Q:B->bool`]
      LOCAL_NORM_INDEX_LE_DECOMPOSITION_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs2:adic_number_b->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `q:B->bool`]
      NUMBER_FIELD_COMPLETION_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC
     `kp = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                              (P:A->bool))` THEN
    ABBREV_TAC
     `nm = algebra_norm
            (kp:adic_number ring,
             fraction_ring(adic_completion_ring (ring_of_integers (m:B ring))
                                                q))
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
                                       (h:A->B) P q)` THEN
    SUBGOAL_THEN
     `!x. x IN (cs2:adic_number_b->bool)
          ==> ring_unit (kp:adic_number ring) (nm x)` ASSUME_TAC THENL
     [EXPAND_TAC "nm" THEN
      ASM_MESON_TAC[ALGEBRA_NORM_UNIT; RING_UNIT_IN_CARRIER;
        FINITE_EXTENSION_FREE_BASIS; FINITE_IMP_FIELD_EXTENSION;
        FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE (\z. ring_mul kp (FST z) (nm (SND z)))
            ((cs:adic_number->bool) CROSS
             (cs2:adic_number_b->bool))` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                 IN_CROSS; RING_UNIT_MUL] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[LE_TRANS; CARD_IMAGE_LE; FINITE_CROSS; CARD_CROSS; LE_MULT2];
      ALL_TAC] THEN
    X_GEN_TAC `a:adic_number` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `ring_unit kp (a:adic_number)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:adic_number` (X_CHOOSE_THEN `b1:adic_number_b`
       STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `q:B->bool`;
                   `a:adic_number`; `c1:adic_number`; `b1:adic_number_b`]
      LOCAL_NORM_DECOMPOSITION_PRODUCT_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:adic_number_b`
     (X_CHOOSE_THEN `b2:adic_number_b` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER_ELEMENT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul kp (c1:adic_number) (nm (c2:adic_number_b))`;
      `b2:adic_number_b`] THEN
    ASM_REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[]);;

let MULT_EQ_LT_FACTOR = prove
 (`!m c n. m * c = n /\ 2 <= c /\ ~(n = 0) ==> m < n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES]
      THENL
   [ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  TRANS_TAC LTE_TRANS `m * 2` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let LOCAL_NORM_INDEX_LE_DECOMPOSITION_ABELIAN =
  let vl_bt_abel_tm =
   `!(k:A ring) (l:B ring) (h:A->B) P Q.
          number_field (k:A ring) /\ number_field (l:B ring) /\
              ring_homomorphism(k,l) (h:A->B) /\
          galois_extension(k,l) h /\
          prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) (Q:B->bool) /\ IMAGE h P SUBSET Q /\
          abelian_group(galois_group(k,l) h)
          ==> ?cs. FINITE cs /\ CARD cs <=
              CARD(group_carrier(decomposition_group(k,l) h Q)) /\
               (!c. c IN cs ==> ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) c) /\
               !a. ring_unit (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P)) a
                   ==> ?c b. c IN cs /\
                             b IN ring_carrier
                                 (fraction_ring(adic_completion_ring
                                     (ring_of_integers l) Q)) /\
                             ring_mul (fraction_ring(adic_completion_ring
                                 (ring_of_integers l) Q))
                              (ring_product (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) Q))
                                (group_carrier(decomposition_group(k,l) h Q))
                                (\f. adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                        Q Q b))
                              (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P Q c)
                                    =
                             adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h P Q a`
                                  in
  let vl_sh_tm =
    let vs, body = strip_forall vl_bt_abel_tm in
    mk_forall(`n:num`, list_mk_forall(vs,
      mk_imp(mk_eq(`CARD(group_carrier(decomposition_group(k:A ring,l:B ring)
          (h:A->B) (Q:B->bool)))`, `n:num`), body))) in
  prove
   (vl_bt_abel_tm,
    SUBGOAL_THEN vl_sh_tm (fun th ->
      REPEAT GEN_TAC THEN MATCH_MP_TAC th THEN MESON_TAC[]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`] THEN
    DISCH_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `cyclic_group(decomposition_group(k:A ring,l:B ring) (h:A->B)
                                       (Q:B->bool))`
    THENL
     [MATCH_MP_TAC LOCAL_NORM_INDEX_LE_DECOMPOSITION_CYCLIC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                                               (Q:B->bool)))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_DECOMPOSITION_INERTIA_GROUPS;
                    NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPEC
     `decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool)`
     NONCYCLIC_GROUP_NONTRIVIAL_CYCLIC_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    ABBREV_TAC
     `H1 = group_carrier(subgroup_generated
            (decomposition_group(k:A ring,l:B ring) (h:A->B) (Q:B->bool))
            {g:B->B})` THEN
    SUBGOAL_THEN
     `(H1:(B->B)->bool) subgroup_of decomposition_group(k:A ring,l:B ring) h Q`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_CYCLIC) THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_PRIMES) THEN
    MP_TAC(SPEC_ALL DECOMPOSITION_SUBGROUP_FIXED_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `m = subfield_generated (l:B ring) (fixed_field l (H1:(B->B)->bool))` THEN
    ABBREV_TAC
     `q = {y | y IN ring_carrier(ring_of_integers (m:B ring)) /\
               I y IN (Q:B->bool)}` THEN
    STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC
     `CARD(group_carrier(decomposition_group(k:A ring,m:B ring) h q))`) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[MULT_EQ_LT_FACTOR; ARITH_RULE `1 < c ==> 2 <= c`];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `q:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL LOCAL_NORM_INDEX_LE_DECOMPOSITION_TOWER) THEN
    ASM_REWRITE_TAC[]);;

let DECOMPOSITION_GROUP_ADIC_COMPLETION_FIELD_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Q:B->bool) (f:B->B).
        number_field l /\ prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0
            l}) /\
        f IN group_carrier(decomposition_group(k,l) h Q)
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
                 f Q Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_automorphism;
        GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
        RING_ISOMORPHISM_IMP_HOMOMORPHISM; ADIC_COMPLETION_FIELD_ISOMORPHISM;
        DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let UNIT_GROUP_HOMOMORPHISM_NORM_COSET_EQ = prove
 (`!(G:C group) (kp:A ring) (lq:B ring) (psi:A->C) (iota:A->B) (nl:B->B) a c b.
        group_homomorphism(unit_group kp,G) psi /\ ring_homomorphism(kp,lq) iota
            /\
        (!a b. ring_unit kp a /\ b IN ring_carrier lq /\ nl b = iota a ==> psi a
            = group_id G) /\
        (!x. x IN ring_carrier lq ==> nl x IN ring_carrier lq) /\
        ring_unit kp a /\ ring_unit kp c /\ b IN ring_carrier lq /\
        ring_mul lq (nl b) (iota c) = iota a
        ==> psi a = psi c`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom iota d2 nlc ua uc b e" THEN
  SUBGOAL_THEN `ring_unit kp (ring_mul kp (a:A) (ring_inv kp c))` (LABEL_TAC
      "un") THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul kp (ring_mul kp (a:A) (ring_inv kp c)) c = a`
      (LABEL_TAC "nc") THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID;
       RING_UNIT_IN_CARRIER; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nl:B->B) b = (iota:A->B) (ring_mul kp a (ring_inv kp c))`
      (LABEL_TAC "nb") THENL
   [ASM_SMT_TAC[RING_MUL_RCANCEL; RING_UNIT_IN_CARRIER; RING_UNIT_IMP_REGULAR;
     RING_UNIT_HOMOMORPHIC_IMAGE;
     RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psi:A->C) (ring_mul kp a (ring_inv kp c)) = group_id G`
      (LABEL_TAC "pn") THENL
   [USE_THEN "d2" MATCH_MP_TAC THEN EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o SPECL [`ring_mul kp (a:A) (ring_inv kp c)`; `c:A`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN
      SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_MUL_LID THEN
  USE_THEN "hom" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM]);;

let UNIT_GROUP_HOMOMORPHISM_KERNEL_NORMS_INDEX_LE = prove
 (`!(G:C group) (kp:A ring) (lq:B ring) (psi:A->C) (iota:A->B) (nl:B->B)
     (cs:A->bool) (D:C->bool).
        group_homomorphism(unit_group kp,G) psi /\ IMAGE psi {c | ring_unit kp
            c} = D /\
        ring_homomorphism(kp,lq) iota /\
        (!x. x IN ring_carrier lq ==> nl x IN ring_carrier lq) /\
        (!x y. x IN ring_carrier lq /\ y IN ring_carrier lq
               ==> nl(ring_mul lq x y) = ring_mul lq (nl x) (nl y)) /\
        nl(ring_1 lq) = ring_1 lq /\
        (!a b. ring_unit kp a /\ b IN ring_carrier lq /\ nl b = iota a ==> psi a
            = group_id G) /\
        (!a b c. ring_unit kp a /\ ring_unit kp c /\ b IN ring_carrier lq /\
                 ring_mul lq (nl b) (iota c) = iota a ==> ring_unit lq b) /\
        FINITE cs /\ CARD cs <= CARD D /\ (!c. c IN cs ==> ring_unit kp c) /\
        (!a. ring_unit kp a
             ==> ?c b. c IN cs /\ b IN ring_carrier lq /\ ring_mul lq (nl b)
                 (iota c) = iota a)
        ==> !a. ring_unit kp a /\ psi a = group_id G
                ==> ?b. b IN ring_carrier lq /\ nl b = iota a`,
  REPEAT GEN_TAC THEN INTRO_TAC
      "hom img iota nlc nlm nl1 d2 ub fin card csu rep" THEN
  SUBGOAL_THEN `!a c b. ring_unit kp a /\ ring_unit kp c /\ b IN ring_carrier lq
      /\
                        ring_mul lq ((nl:B->B) b) ((iota:A->B) c) = iota a ==>
                            (psi:A->C) a = psi c`
   (LABEL_TAC "s1") THENL
   [ASM_SMT_TAC[UNIT_GROUP_HOMOMORPHISM_NORM_COSET_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (psi:A->C) cs = D` (LABEL_TAC "s2") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN cs /\ y IN cs /\ (psi:A->C) x = psi y ==> x = y`
      (LABEL_TAC "inj") THENL
   [ASM_SMT_TAC[CARD_IMAGE_EQ_INJ; CARD_IMAGE_LE];
    ALL_TAC] THEN
  USE_THEN "rep" (MP_TAC o C MATCH_MP (ISPEC `kp:A ring` RING_UNIT_1)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `b1:B` (CONJUNCTS_THEN2
      (LABEL_TAC "c1")
    (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "e1"))))) THEN
  SUBGOAL_THEN `ring_unit lq (b1:B)` (LABEL_TAC "ub1") THENL
   [ASM_SMT_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_RINV_UNIQUE; RING_UNIT_IN_CARRIER; RING_UNIT_INV;
    RING_MUL_RINV; RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1;
      RING_MUL]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL_V1_T1 =
`!(k:A ring) (l:B ring) (h:A->B)
 (art:((A->complex)->complex)#
  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) P Q
 (jp:((num->A->bool)#(num->A->bool)->bool)->
     ((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
      group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
       art /\
      (!x. x IN principal_ideles k
           ==> art x = group_id(galois_group(k,l) h)) /\
      (!x. x IN group_carrier(unit_group(adele_ring k))
           ==> (art x = group_id(galois_group(k,l) h) <=>
                x IN group_setmul (unit_group(adele_ring k))
                      (principal_ideles k)
                      (IMAGE (idelic_norm (k,l) h)
                        (group_carrier(unit_group(adele_ring l)))))) /\
      IMAGE art (group_carrier(unit_group(adele_ring k))) =
      group_carrier(galois_group(k,l) h) /\
      (?S0 m0.
         FINITE S0 /\
         (!P. P IN S0
              ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
         (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN S0) /\
                prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                ==> group_carrier(inertia_group(k,l) h
                                   (ring_of_integers l) Q) = {I}) /\
         ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              m0 SUBSET P
              ==> P IN S0) /\
         !x. idele_adjuster k m0 x (ring_1 k)
             ==> art x = idele_frobenius_outside (k,l) h S0 x) /\
      prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
      prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
      (!c. jp c =
           (ring_1(infinite_adele_ring k),
            RESTRICTION {P' | prime_ideal (ring_of_integers k) P' /\
                              ~(P' = {ring_0 k})}
             (\P'. if P' = P then c
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P'))))) /\
      (!c. ring_unit
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)) c
           ==> art (jp c) IN group_carrier(decomposition_group(k,l) h Q))
      ==> IMAGE (\c. art (jp c))
           {c | ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 c} =
          group_carrier(decomposition_group(k,l) h Q) /\
          (!a. ring_unit
                (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                a
               ==> (art (jp a) = group_id(galois_group(k,l) h) <=>
                    ?b. b IN
                        ring_carrier
                         (fraction_ring(adic_completion_ring
                                             (ring_of_integers l) Q)) /\
                        ring_product
                         (fraction_ring(adic_completion_ring
                                             (ring_of_integers l) Q))
                         (group_carrier(decomposition_group(k,l) h Q))
                         (\f. adic_completion_field_hom
              (ring_of_integers l,ring_of_integers l) f Q Q b) =
                        adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P Q a)) /\
          (!H' a b. H' subgroup_of decomposition_group(k,l) h Q /\
                    ring_unit
                     (fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P)) a /\
                    b IN ring_carrier
                          (fraction_ring(adic_completion_ring
                                              (ring_of_integers l) Q)) /\
                    (!f. f IN H' ==> adic_completion_field_hom
              (ring_of_integers l,ring_of_integers l) f Q Q b = b) /\
                    ring_product
                     (fraction_ring(adic_completion_ring
                                         (ring_of_integers l) Q))
                     (IMAGE (\d. left_coset (decomposition_group(k,l) h Q)
                                d H')
                       (group_carrier(decomposition_group(k,l) h Q)))
                     (\cs. adic_completion_field_hom
              (ring_of_integers l,ring_of_integers l) (CHOICE cs) Q Q b) =
                    adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P Q a
                    ==> art (jp a) IN H') /\
          IMAGE (\c. art (jp c))
           {c | ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 c /\
                finite_adele_valuation (ring_of_integers k) P (SND(jp c)) =
                &0} =
          group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) /\
          (!ph c. ph IN group_carrier(galois_group(k,l) h) /\
                  (!x. x IN ring_carrier(ring_of_integers l)
                       ==> ring_sub l (ph x)
                            (ring_pow l x (ideal_norm (ring_of_integers k) P))
                           IN Q) /\
                  ring_unit
                   (fraction_ring(adic_completion_ring
                                   (ring_of_integers k) P)) c
                  ==> group_div (galois_group(k,l) h) (art (jp c))
                       (group_zpow (galois_group(k,l) h) ph
                         (finite_adele_valuation (ring_of_integers k) P
                           (SND(jp c)))) IN
                      group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q))`;;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS = fst (strip_forall
  IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL_V1_T1);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY,
  IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_CN = dest_imp (snd
  (strip_forall IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL_V1_T1));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C5_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
   (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY, last (conjuncts
    IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_CN)));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C5 = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C5_TM,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN
      THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`S0:(A->bool)->bool`;
      `m0:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_JP_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
   (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY,
  `!c:(num->A->bool)#(num->A->bool)->bool.
     SND((jp:((num->A->bool)#(num->A->bool)->bool)->
             ((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) c)
        (P:A->bool) = c`));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_JP = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_JP_TM,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION;
      IN_ELIM_THM]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C4_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY, List.nth (conjuncts
    IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_CN) 3));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C4 = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C4_TM,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASSUME_TAC(MATCH_MP
        IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C5 th);
      REWRITE_TAC[finite_adele_valuation; MATCH_MP
                  IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_JP th]] THEN
    STRIP_ASSUME_TAC th) THENL
   [SUBGOAL_THEN
     `group_carrier(decomposition_group(k:A ring,l:B ring) h Q) SUBSET
      group_carrier(galois_group(k,l) h)`
    (ASSUME_TAC o REWRITE_RULE[SUBSET]) THENL
     [REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:adic_number` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun vth ->
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `ph:B->B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`ph:B->B`; `c:adic_number`]) THEN
      REWRITE_TAC[vth; GROUP_ZPOW_0])) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[group_div; GROUP_INV_ID] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th -> if is_forall (concl th) &&
        can (find_term (fun t -> is_const t && fst (dest_const t) =
            "RESTRICTION")) (concl th)
        then ASSUME_TAC(GEN_REWRITE_RULE I [GSYM FUN_EQ_THM] th) else NO_TAC)
            THEN
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [GSYM o_DEF] THEN
    MATCH_MP_TAC INERTIA_GROUP_SUBSET_IDELIC_ARTIN_MAP_LOCAL_UNITS THEN
    MAP_EVERY EXISTS_TAC [`P:A->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`]
          THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`S0:(A->bool)->bool`; `m0:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C3_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
   (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY, List.nth (conjuncts
    IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_CN) 2));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_JP th = try (match lhs
  (snd (strip_forall (concl th))) with
    Comb(Var("jp",_),_) -> true | _ -> false) with _ -> false;;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_PROD th = try (match
  strip_comb (lhs (concl th)) with
    (Const("ring_product",_),[_;_;_]) -> true | _ -> false) with _ -> false;;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_SG th = try
  fst(dest_const(fst(strip_comb(concl th)))) =
    "subgroup_of" with _ -> false;;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C3 = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C3_TM,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o check
      IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_SG) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (l:B
       ring)) Q))
              (b:adic_number_b)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
        (CHOICE (H':(B->B)->bool)) Q Q
        (b:adic_number_b) = b` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC CHOICE_DEF THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id(decomposition_group(k:A ring,l:B ring) h Q)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (l:B
         ring)) Q))
        (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
            (h:A->B) P Q
          (a:adic_number))` MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) P)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_PROD) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_UNIT_PRODUCT o lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_MESON_TAC[FINITE_DECOMPOSITION_INERTIA_GROUPS;
                    NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `H':(B->B)->bool`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `group_id(decomposition_group(k:A ring,l:B ring) h Q)` THEN
    ASM_SIMP_TAC[LEFT_COSET_ID; GROUP_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if
                IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_JP th then
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `art:adele->B->B`;
      `P:A->bool`; `Q:B->bool`; `H':(B->B)->bool`; `a:adic_number`]
      IDELIC_ARTIN_MAP_LOCAL_COSET_NORM_SUBGROUP) THEN
    REWRITE_TAC[GSYM th] else NO_TAC) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; GSYM CHOICE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MAP_EVERY EXISTS_TAC [`S0:(A->bool)->bool`; `m0:A->bool`] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         EXISTS_TAC `b:adic_number_b` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_PROD_TRIV = prove
 (`!r (G:A group) (f:A->B) (g:(A->bool)->B).
        (!x. x IN group_carrier G ==> g {x} = f x)
        ==> ring_product r (IMAGE (\d. left_coset G d {group_id G})
            (group_carrier G)) g =
            ring_product r (group_carrier G) f`,
  ASM_SMT_TAC[LEFT_COSET_TRIVIAL; RING_PRODUCT_IMAGE; RING_PRODUCT_EQ; o_THM]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2_CN = List.nth (conjuncts
  IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_CN) 1;;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2B_TM = let av, bod =
  dest_forall IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2_CN in let u, ie
  = dest_imp
    bod in
  let l, r = dest_iff ie in
  list_mk_forall (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
    (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY, mk_forall (av, mk_imp
    (u, mk_imp (r,
      l)))));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2B = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2B_TM,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "c3" (MATCH_MP
    IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C3 th) THEN
    STRIP_ASSUME_TAC th) THEN
  FIRST_X_ASSUM(K ALL_TAC o check
                IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_JP) THEN
  X_GEN_TAC `a:adic_number` THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:adic_number_b` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_id(decomposition_group(k:A ring,l:B ring) h Q) = I /\
                group_id(galois_group(k,l) h) = I` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED; GALOIS_GROUP];
       ALL_TAC] THEN
  REMOVE_THEN "c3" (MP_TAC o SPECL
   [`{group_id(decomposition_group(k:A ring,l:B ring) h Q)}`; `a:adic_number`;
    `b:adic_number_b`]) THEN
  REWRITE_TAC[IN_SING; TRIVIAL_SUBGROUP_OF; FORALL_UNWIND_THM2] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    FIRST_X_ASSUM(fun th -> if
      IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_PROD th then
                  GEN_REWRITE_TAC RAND_CONV
        [GSYM th]
                            else NO_TAC) THEN
    MATCH_MP_TAC IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_PROD_TRIV THEN
      X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPEC `{x:B->B}` CHOICE_DEF) THEN REWRITE_TAC[NOT_INSERT_EMPTY;
        IN_SING]]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1_CN = hd (conjuncts
  IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_CN);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_DFROB = prove
 (`!(h:A->B) k l b Q ph d.
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     subring_generated l (ring_carrier b) = b /\
     (!f. f IN group_carrier(galois_group(k,l) h)
          ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
     maximal_ideal b Q /\ FINITE(ring_carrier(quotient_ring b Q)) /\
     ph IN group_carrier(decomposition_group(k,l) h Q) /\
     (!x. x IN ring_carrier b
          ==> ring_sub l (ph x)
               (ring_pow l x (CARD {ring_coset b Q (h a) | a |
                                    a IN ring_carrier k /\ h a IN ring_carrier
                                      b}))
              IN Q) /\
     d IN group_carrier(decomposition_group(k,l) h Q)
     ==> ?t. group_div (galois_group(k,l) h) d (group_pow (galois_group(k,l)
         h) ph t) IN
             group_carrier(inertia_group(k,l) h b Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
       RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN group_carrier(decomposition_group(k,l) (h:A->B) Q)
                    ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b`
                        ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
       ALL_TAC] THEN
  MP_TAC(SPEC_ALL SUBRING_GENERATED_QUOTIENT_RING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM
      th])) THEN
  ABBREV_TAC
   `kP = subring_generated (quotient_ring b Q)
          (IMAGE (ring_coset b Q o (h:A->B))
                 {a | a IN ring_carrier k /\ h a IN ring_carrier b})` THEN
  SUBGOAL_THEN `field_extension(kP,quotient_ring b (Q:B->bool)) I` ASSUME_TAC
      THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_SUBRING_GENERATED_FINITE; FIELD_QUOTIENT_RING];
     ALL_TAC] THEN
  MP_TAC(SPEC_ALL DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = \(f:B->B) X. if X IN ring_carrier(quotient_ring b Q) then
      IMAGE f X else X` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(r:(B->B)->(B->bool)->(B->bool)) ph =
                (\X. if X IN ring_carrier(quotient_ring b Q)
                     then ring_pow (quotient_ring b Q) X
                         (CARD(ring_carrier(kP:(B->bool)ring))) else X)`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
       `X:B->bool` THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `X IN ring_carrier(quotient_ring b (Q:B->bool))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    ASM_SIMP_TAC[DECOMPOSITION_GROUP_IMAGE_RING_COSET] THEN
    MP_TAC(ISPECL [`b:B ring`; `quotient_ring b (Q:B->bool)`;
                   `ring_coset b (Q:B->bool)`] RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `CARD(ring_carrier(kP:(B->bool)ring))`])
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(ph:B->B) x IN ring_carrier b` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_COSET_EQ; RING_POW; RING_SUB_SUBRING_GENERATED;
      RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(B->bool)->(B->bool)`; `kP:(B->bool)ring`; `quotient_ring
      b (Q:B->bool)`;
                 `(r:(B->B)->(B->bool)->(B->bool)) d`]
                   GALOIS_GROUP_FINITE_FIELD_FROBENIUS_POW) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
       THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` (ASSUME_TAC o CONJUNCT2)) THEN
  EXISTS_TAC `t:num` THEN
  SUBGOAL_THEN `group_div (galois_group(k,l) h) d (group_pow
      (galois_group(k,l) h) ph t) =
                group_div (decomposition_group(k,l) h Q) d
                 (group_pow (decomposition_group(k,l) (h:A->B) Q) ph t)`
                     SUBST1_TAC THENL
   [REWRITE_TAC[decomposition_group; GROUP_DIV_SUBGROUP_GENERATED;
       GROUP_POW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  ASM_SMT_TAC[GROUP_DIV; GROUP_POW; GROUP_HOMOMORPHISM_DIV;
    GROUP_HOMOMORPHISM_POW; GROUP_DIV_REFL; GALOIS_GROUP_FROBENIUS]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VAL1 = prove
 (`!(r:A ring) P
    (jp:adic_number->D#finite_adele).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     (!c. SND (jp c) P = c)
     ==> ?c. ring_unit (fraction_ring(adic_completion_ring r P)) c /\
             finite_adele_valuation r P (SND (jp c)) = &1`,
  ASM_SMT_TAC[FINITE_IDELE_UNIFORMIZER; RING_UNIT_FINITE_ADELE_RING;
    IN_CARTESIAN_PRODUCT; finite_adele_valuation]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_SG_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY,
   mk_icomb (mk_icomb (`(subgroup_of):(C->bool)->C group->bool`,
     lhs IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1_CN),
    `galois_group(k:A ring,l:B ring) (h:A->B)`)));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_SG = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_SG_TM,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(fraction_ring(adic_completion_ring (ring_of_integers
      k) (P:A->bool)))` THEN
  REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP); CARRIER_SUBGROUP_OF] THEN
  REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1T =
  `c1:(num->A->bool)#(num->A->bool)->bool`;;

let IN_SUBGROUP_DIV_POW = prove
 (`!G (s:A->bool) i d p x t.
        group_div G x p IN i /\ s subgroup_of G /\ i SUBSET s /\
        d IN group_carrier G /\ p IN group_carrier G /\ x IN s /\
        group_div G d (group_pow G p t) IN i
        ==> d IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_div G x p)) x:A = p /\
    group_mul G (group_div G d (group_pow G p t)) (group_pow G p t) = d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_POW;
     GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET];
    ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_SUBGROUP_POW]]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY,
   IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1_CN));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1 = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1_TM,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [STRIP_ASSUME_TAC th THEN FIRST_X_ASSUM(K ALL_TAC o check
        IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_JP) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_SIMP_TAC[]];
      ASSUME_TAC th]) THEN
  FIRST_ASSUM(LABEL_TAC "c4" o MATCH_MP
              IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C4) THEN
  FIRST_ASSUM(LABEL_TAC "c5" o MATCH_MP
              IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C5) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_JP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_SG) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check
                IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_IS_JP) THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `d:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ph:B->B` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers(l:B
      ring)`; `Q:B->bool`;
                 `ph:B->B`; `d:B->B`]
                   IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_DFROB) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW)
       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      IDEAL_NORM_RESIDUE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
        MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    DISCH_THEN(X_CHOOSE_TAC `t:num`)] THEN
  MP_TAC(ISPEC (List.nth IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS 6)
         (ISPECL [`ring_of_integers(k:A ring)`;
      `P:A->bool`] IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VAL1)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    REWRITE_TAC[ring_of_integers; SUBRING_GENERATED] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1T
               STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `d IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)) /\
    ph IN group_carrier(galois_group(k,l) h)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "c5" (MP_TAC o SPECL [`ph:B->B`;
    IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1T]) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] IN_SUBGROUP_DIV_POW)) THEN
  EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "c4" (SUBST1_TAC o SYM) THEN SET_TAC[];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1T THEN
    ASM_REWRITE_TAC[]]);;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2_TM = list_mk_forall
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS, mk_imp
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY,
   IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2_CN));;

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2 = prove
  (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2_TM,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  MATCH_MP_TAC(MESON[]
   `(!a:D. P a /\ X a ==> E a) /\ (!a. P a ==> E a ==> X a)
    ==> !a. P a ==> (X a <=> E a)`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
      IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2B)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                                             (Q:B->bool)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_DECOMPOSITION_INERTIA_GROUPS;
                  NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    LOCAL_NORM_INDEX_LE_DECOMPOSITION_ABELIAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:adic_number->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC UNIT_GROUP_HOMOMORPHISM_KERNEL_NORMS_INDEX_LE THEN
  MAP_EVERY EXISTS_TAC [`cs:adic_number->bool`;
    `group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                                       (Q:B->bool))`] THEN
  REWRITE_TAC[ETA_AX; RING_PRODUCT] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
      IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1);
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_COMPLETION_NORM_PRODUCT; RING_MUL;
      ALGEBRA_NORM_MUL; RING_HOMOMORPHISM_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER];
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN X_GEN_TAC `f:B->B` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MATCH_MP_TAC(SPEC_ALL DECOMPOSITION_GROUP_ADIC_COMPLETION_FIELD_HOM) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP
      IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2B) THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a:adic_number`; `b:adic_number_b`;
      `c:adic_number`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(SPEC_ALL LOCAL_NORM_DECOMPOSITION_PRODUCT_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* V1: the idelic Artin map is a local reciprocity map at each prime. The    *)
(* lemmas IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1 to _VL1_C5 above *)
(* are its five conjuncts; the Frobenius of the residue field extension in   *)
(* _VL1_DFROB is GALOIS_GROUP_FINITE_FIELD_FROBENIUS_POW                     *)
(* (Library/galois.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN =
  prove
   (IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL_V1_T1,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ACCEPT_TAC(end_itlist CONJ
     (map (fun th -> MATCH_MP (SPECL
       IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_VS th) (ASSUME
       IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_HY))
          [IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C1;
           IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C2;
           IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C3;
           IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C4;
           IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN_VL1_C5])));;

let DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN_AD310_SUB = prove
 (`!G (D:A->bool) x y.
      D subgroup_of G /\ x IN group_carrier G /\ y IN D /\
      group_div G x y IN D
      ==> x IN D`,
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; group_div; GROUP_MUL_ASSOC;
    GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID; IN_SUBGROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN: for an abelian  *)
(* extension l/k of number fields and art with the interface of              *)
(* IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN, the image of the local        *)
(* ideles jp c (c a unit of the completion K_P) is the decomposition group   *)
(* at Q and the image of those of valuation 0 is the inertia group at Q.     *)
(* This drops the decomposition-group antecedent of                          *)
(* IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN: art (jp c) is an inertia      *)
(* element times a power of an arithmetic Frobenius at Q                     *)
(* (IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN of FLT/cft_local.ml,              *)
(* NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS), so it lies in the              *)
(* decomposition group.                                                      *)
(* ------------------------------------------------------------------------- *)

let DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN =
  prove
 ( `!(k:A ring) (l:B ring) (h:A->B)
   (art:adele->B->B) P Q
   (jp:adic_number->
       adele).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
         art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
        (!x. x IN group_carrier(unit_group(adele_ring k))
             ==> (art x = group_id(galois_group(k,l) h) <=>
                  x IN group_setmul (unit_group(adele_ring k))
                        (principal_ideles k)
                        (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))))) /\
        IMAGE art (group_carrier(unit_group(adele_ring k))) =
        group_carrier(galois_group(k,l) h) /\
        (?S0 m0.
           FINITE S0 /\
           (!P. P IN S0
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S0) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S0) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S0 x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        (!c. jp c =
             (ring_1(infinite_adele_ring k),
              RESTRICTION {P' | prime_ideal (ring_of_integers k) P' /\
                                ~(P' = {ring_0 k})}
               (\P'. if P' = P then c
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) P')))))
        ==> IMAGE (\c. art (jp c))
             {c | ring_unit
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   c} =
            group_carrier(decomposition_group(k,l) h Q) /\
            IMAGE (\c. art (jp c))
             {c | ring_unit
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   c /\
                  finite_adele_valuation (ring_of_integers k) P (SND(jp c)) =
                  &0} =
            group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC_ALL IDELIC_ARTIN_MAP_LOCAL_RECIPROCITY_ABELIAN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `c:adic_number` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(ph:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(ph:B->B) IN group_carrier(decomposition_group(k:A ring,l:B ring) h Q)`
      THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o
      SPEC `c:adic_number`) THEN
    DISCH_THEN(LABEL_TAC "gi") THEN
    MATCH_MP_TAC
      DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN_AD310_SUB THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN
    USE_THEN "gi" (fun th -> EXISTS_TAC (rand(lhand(concl th)))) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      UNDISCH_TAC
       `group_homomorphism(unit_group(adele_ring k),
                           galois_group(k:A ring,l:B ring) h)
         (art:adele->B->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[LOCAL_IDELES_UNIT];
      ASM_SMT_TAC[IN_SUBGROUP_ZPOW; decomposition_group;
        SUBGROUP_SUBGROUP_GENERATED];
      USE_THEN "gi" MP_TAC THEN
      MATCH_MP_TAC(SET_RULE
        `!s t (x:B->B). s SUBSET t ==> x IN s ==> x IN t`) THEN
      ASM_SMT_TAC[inertia_group; decomposition_group; SUBGROUP_GENERATED_MONO]];
    SIMP_TAC[]]);;
