(* ========================================================================= *)
(* The local reciprocity map k^x -> Gal(k^ab/k).                             *)
(*                                                                           *)
(* For a local field k of characteristic zero with algebraic closure c, the  *)
(* Artin maps of the finite abelian extensions e of k in c (local_artin_map, *)
(* ANT/local_reciprocity.ml) are compatible under restriction                *)
(* (LOCAL_ARTIN_MAP_RESTRICTION), so they assemble into                      *)
(* local_reciprocity_map (k,c) j, a homomorphism from k^x to the Galois      *)
(* group of the maximal abelian extension k^ab = maximal_abelian_subfield    *)
(* (Library/galois.ml): it is the unique homomorphism whose restriction to   *)
(* every finite abelian e is the Artin symbol at e (LOCAL_RECIPROCITY_MAP).  *)
(* A unit is a norm from a finite abelian e iff its image fixes e            *)
(* (LOCAL_RECIPROCITY_MAP_NORM_GROUP), and on the unramified extension of    *)
(* degree d the image of x restricts to Frobenius to the power v(x)          *)
(* (LOCAL_RECIPROCITY_MAP_UNRAMIFIED).                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 22 theorems of this file are kept.  *)

needs "ANT/local_reciprocity.ml";;

(* ------------------------------------------------------------------------- *)
(* The value of the Artin map at a finite level is a coset of the derived    *)
(* subgroup, determined by any of its elements; at an abelian level it is a  *)
(* single automorphism.                                                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_COSET = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> ?s. s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
                local_artin_map (k,c) j e x =
                right_coset (galois_group(k,subfield_generated c e) j)
                  (derived_subgroup(galois_group(k,subfield_generated c e) j))
                  s`,
  MATCH_ACCEPT_TAC LOCAL_ARTIN_MAP_SYMBOL);;

let IN_LOCAL_ARTIN_MAP = prove
 (`!(k:A ring) (c:B ring) j e x s.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> (s IN local_artin_map (k,c) j e x <=>
             s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
             local_artin_map (k,c) j e x =
             right_coset (galois_group(k,subfield_generated c e) j)
               (derived_subgroup(galois_group(k,subfield_generated c e) j))
               s)`,
  ASM_SMT_TAC[LOCAL_ARTIN_MAP_COSET; IN_RIGHT_COSET_EQ;
    SUBGROUP_DERIVED_SUBGROUP; RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET]);;

let LOCAL_ARTIN_MAP_ABELIAN = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_abelian_subfields (k,c) j /\ ring_unit k x
        ==> ?s. s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
                local_artin_map (k,c) j e x = {s}`,
  ASM_SMT_TAC[IN_FINITE_ABELIAN_SUBFIELDS; LOCAL_ARTIN_MAP_COSET;
    DERIVED_SUBGROUP_EQ_TRIVIAL; RIGHT_COSET_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Restriction from a larger finite Galois level maps the Artin coset into   *)
(* the Artin coset of the smaller level.                                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_RESTRICTION = prove
 (`!(k:A ring) (c:B ring) j e e' x s.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        ring_unit k x /\ s IN local_artin_map (k,c) j e' x
        ==> (\y. if y IN e then s y else y) IN local_artin_map (k,c) j e x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `x:A`;
                 `s:B->B`] IN_LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LOCAL_ARTIN_MAP_TOWER] THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
  REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP_TOWER_SETTING) THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER;
    GROUP_EPIMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocity map: the element of Gal(k^ab/k) whose restriction to each *)
(* finite abelian extension e is the Artin symbol at e.                      *)
(* ------------------------------------------------------------------------- *)

let local_reciprocity_map = new_definition
 `local_reciprocity_map (k:A ring,c:B ring) (j:A->B) x =
    @f. f IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        !e. e IN finite_abelian_subfields(k,c) j
            ==> (\y. if y IN e then f y else y) IN
                local_artin_map (k,c) j e x`;;
let LOCAL_ARTIN_MAP_IN_GALOIS_GROUP = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> ~(local_artin_map (k,c) j e x = {}) /\
            local_artin_map (k,c) j e x SUBSET
            group_carrier(galois_group(k,subfield_generated c e) j)`,
  ASM_SMT_TAC[LOCAL_ARTIN_MAP_COSET; SUBGROUP_DERIVED_SUBGROUP;
    RIGHT_COSET_NONEMPTY; RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET]);;

let LOCAL_RECIPROCITY_MAP_EXISTS = prove
 (`!(k:A ring) (c:B ring) j x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x
        ==> ?f. f IN group_carrier
                  (galois_group(k,subfield_generated c
                                   (maximal_abelian_subfield(k,c) j)) j) /\
                !e. e IN finite_abelian_subfields(k,c) j
                    ==> (\y. if y IN e then f y else y) IN
                        local_artin_map (k,c) j e x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION;
    ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN finite_galois_subfields(k,subfield_generated c m) (j:A->B)
        ==> e SUBSET m /\ e subfield_of c /\
            e IN finite_galois_subfields(k,c) j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS;
     SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ;
     FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED;
     CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (m:B->bool)`;
                 `\e:B->bool. local_artin_map (k,c) (j:A->B) e x`]
    GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[galois_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
        can (term_match []
          `!e. e IN finite_galois_subfields(k,l) (j:A->B) ==> P e`)
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                   SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
      MATCH_MP_TAC LOCAL_ARTIN_MAP_IN_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `s:B->B` THEN
    DISCH_TAC THEN MATCH_MP_TAC LOCAL_ARTIN_MAP_RESTRICTION THEN
    EXISTS_TAC `e':B->bool` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
        can (term_match []
          `!e. e IN finite_galois_subfields(k,l) (j:A->B) ==> P e`)
          (concl th) &&
        can (find_term (fun t -> t = `f:B->B`)) (concl th))) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[maximal_abelian_subfield] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; IN_FINITE_ABELIAN_SUBFIELDS]);;

let LOCAL_RECIPROCITY_MAP_UNIQUE = prove
 (`!(k:A ring) (c:B ring) j x f g.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x /\
        f IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        g IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        (!e. e IN finite_abelian_subfields(k,c) j
             ==> (\y. if y IN e then f y else y) IN
                 local_artin_map (k,c) j e x) /\
        (!e. e IN finite_abelian_subfields(k,c) j
             ==> (\y. if y IN e then g y else y) IN
                 local_artin_map (k,c) j e x)
        ==> f = g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION;
    ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN m` THENL
   [ASM_SMT_TAC[maximal_abelian_subfield; IN_UNIONS; LOCAL_ARTIN_MAP_ABELIAN];
    SUBGOAL_THEN
     `!z:B->B. z IN group_carrier(galois_group(k,subfield_generated c m)
                                              (j:A->B))
               ==> z y = y`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes;
      CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;
let LOCAL_RECIPROCITY_MAP_PROPERTY = prove
 (`!(k:A ring) (c:B ring) j x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x
        ==> local_reciprocity_map (k,c) j x IN
            group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
            !e. e IN finite_abelian_subfields(k,c) j
                ==> (\y. if y IN e then local_reciprocity_map (k,c) j x y
                         else y) IN local_artin_map (k,c) j e x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[local_reciprocity_map] THEN
  ASM_SMT_TAC[LOCAL_RECIPROCITY_MAP_EXISTS]);;

let LOCAL_ARTIN_MAP_RESTRICTION_MUL = prove
 (`!(k:A ring) (c:B ring) j e x y f1 f2.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_abelian_subfields(k,c) j /\
        ring_unit k x /\ ring_unit k y /\
        f1 IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        f2 IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        (\z. if z IN e then f1 z else z) IN local_artin_map (k,c) j e x /\
        (\z. if z IN e then f2 z else z) IN local_artin_map (k,c) j e y
        ==> (\z. if z IN e then (f1 o f2) z else z) IN
            local_artin_map (k,c) j e (ring_mul k x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION;
    ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_ABELIAN_SUBFIELDS]) THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m /\ e subfield_of c` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(k,subfield_generated c e) (j:A->B)` THEN
  MAP_EVERY (fun (u,v) ->
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; u; v]
      IN_LOCAL_ARTIN_MAP))
   [`x:A`,`\z:B. if z IN e then f1 z else z`;
    `y:A`,`\z:B. if z IN e then f2 z else z`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`] o
             MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (el 3 (CONJUNCTS ABELIANIZATION)) o
    rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(\z:B. if z IN e then (f1 o f2) z else z) =
                group_mul G (\z. if z IN e then f1 z else z)
                            (\z. if z IN e then f2 z else z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (m:B->bool)`;
                   `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
               CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPECL [`f1:B->B`; `f2:B->B`] o
               MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)];
    ASM_SMT_TAC[IN_RIGHT_COSET_SELF; SUBGROUP_DERIVED_SUBGROUP; GROUP_MUL]]);;

let LOCAL_RECIPROCITY_MAP = prove
 (`!(k:A ring) (c:B ring) j.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j
        ==> group_homomorphism
             (unit_group k,
              galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j)
             (local_reciprocity_map (k,c) j) /\
            (!e x. e IN finite_abelian_subfields(k,c) j /\ ring_unit k x
                   ==> local_artin_map (k,c) j e x =
                       {\y. if y IN e then local_reciprocity_map (k,c) j x y
                            else y}) /\
            (!f. group_homomorphism
                    (unit_group k,
                     galois_group(k,subfield_generated c
                                      (maximal_abelian_subfield(k,c) j)) j)
                    f /\
                   (!e x. e IN finite_abelian_subfields(k,c) j /\
                          ring_unit k x
                          ==> (\y. if y IN e then f x y else y) IN
                              local_artin_map (k,c) j e x)
                   ==> !x. ring_unit k x
                           ==> f x = local_reciprocity_map (k,c) j x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
      IN_ELIM_THM; LOCAL_RECIPROCITY_MAP_PROPERTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `ring_mul k x y:A`]
    LOCAL_RECIPROCITY_MAP_UNIQUE) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; LOCAL_RECIPROCITY_MAP_PROPERTY] THEN
    CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; LOCAL_RECIPROCITY_MAP_PROPERTY; GALOIS_GROUP];
    ASM_SIMP_TAC[LOCAL_ARTIN_MAP_RESTRICTION_MUL;
      LOCAL_RECIPROCITY_MAP_PROPERTY]];
    ASM_SMT_TAC[LOCAL_ARTIN_MAP_ABELIAN; LOCAL_RECIPROCITY_MAP_PROPERTY];
    X_GEN_TAC `f:A->B->B` THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_UNIQUE) THEN
  ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_PROPERTY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* At a finite abelian level, a unit is a norm iff its image fixes e.        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_MAP_NORM_GROUP = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_abelian_subfields(k,c) j /\ ring_unit k x
        ==> (x IN norm_group (k,subfield_generated c e) j <=>
             !y. y IN e ==> local_reciprocity_map (k,c) j x y = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_FINITE_ABELIAN_SUBFIELDS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP; ABELIANIZATION] THEN
  MP_TAC(SPEC_ALL LOCAL_RECIPROCITY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:B->bool`; `x:A`] o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_SMT_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL; IN_FINITE_ABELIAN_SUBFIELDS;
    GALOIS_GROUP; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* On the unramified extension of degree d: Frobenius to the power v(x).     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_UNRAMIFIED_EXTENSION_ABELIAN = prove
 (`!(k:A ring) (c:B ring) j d.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        0 < d
        ==> ring_carrier(local_unramified_extension (k,c) j d) IN
            finite_abelian_subfields (k,c) j /\
            ring_carrier(local_unramified_extension (k,c) j d) SUBSET
            maximal_abelian_subfield (k,c) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(e:B->bool) IN u /\ m = UNIONS u ==> e IN u /\ e SUBSET m`) THEN
  ASM_SIMP_TAC[maximal_abelian_subfield; IN_FINITE_ABELIAN_SUBFIELDS;
    LOCAL_UNRAMIFIED_EXTENSION] THEN
  ASM_SMT_TAC[local_unramified_extension;
    SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; CYCLIC_IMP_ABELIAN_GROUP;
    cyclic_group; LOCAL_FROBENIUS_LIFT_EXISTS;
    LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS]);;

let LOCAL_RECIPROCITY_MAP_UNRAMIFIED = prove
 (`!(k:A ring) (c:B ring) j d z x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        0 < d /\ local_frobenius_lift (k,c) j z /\ ring_unit k x
        ==> (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                 then local_reciprocity_map (k,c) j x y else y) =
            group_zpow
              (galois_group(k,local_unramified_extension (k,c) j d) j)
              (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                   then z y else y)
              (local_valuation k x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_UNRAMIFIED_EXTENSION_ABELIAN) THEN
  ASM_REWRITE_TAC[IN_FINITE_ABELIAN_SUBFIELDS] THEN
  SUBGOAL_THEN
   `subfield_generated c
     (ring_carrier(local_unramified_extension (k,c) (j:A->B) d)) =
    local_unramified_extension (k,c) j d`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[local_unramified_extension;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL LOCAL_RECIPROCITY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_carrier(local_unramified_extension (k,c) (j:A->B) d)`; `x:A`] o
   CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[IN_FINITE_ABELIAN_SUBFIELDS; LOCAL_ARTIN_MAP_UNRAMIFIED] THEN
  SUBGOAL_THEN
   `derived_subgroup
     (galois_group(k,local_unramified_extension (k,c) (j:A->B) d) j) =
    {group_id(galois_group(k,local_unramified_extension (k,c) j d) j)}`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_TRIVIAL; GROUP_ZPOW;
               LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS] THEN
  SET_TAC[]);;
