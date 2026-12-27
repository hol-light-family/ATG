(* ========================================================================= *)
(* Tate cohomology Hhat^k(G,M) of a finite group G with coefficients in an   *)
(* r[G]-module M, in every degree k, as the cohomology of the complete       *)
(* complex of inhomogeneous cochains (group_tate_cohomology). In degrees k   *)
(* >= 0 the complex is the cochain complex with the coboundary; in degrees k *)
(* = -m-1 <= -2 it is the complex of inhomogeneous chains G^m -> M with the  *)
(* homology boundary; the splice from degree -1 to 0 is the norm.            *)
(* ========================================================================= *)
(* Part 1 has the bridges to Algebra/. In degrees k >= 1 the group is        *)
(* group_cohomology (GROUP_TATE_COHOMOLOGY_POSITIVE); in degree 0 it is      *)
(* isomorphic to group_tate_cohomology_0, the invariants modulo the norms    *)
(* (GROUP_TATE_COHOMOLOGY_ZERO); in degree -1 to                             *)
(* group_tate_cohomology_minus1, the kernel of the norm modulo the           *)
(* augmentation span (GROUP_TATE_COHOMOLOGY_MINUS_ONE); and every Hhat^k is  *)
(* an r-module (MODULE_GROUP_TATE_COHOMOLOGY). The last needs d o d = 0 in   *)
(* every degree (GROUP_TATE_DIFFERENTIAL): for k >= 0 Algebra's              *)
(* GROUP_COBOUNDARY_COBOUNDARY; the coboundary of a norm is 0 since norms    *)
(* are invariant (GROUP_TATE_COBOUNDARY_NORM); the norm of the boundary of a *)
(* 1-chain is 0 (GROUP_TATE_NORM_BOUNDARY); and the homology boundary        *)
(* squares to 0 (GROUP_TATE_BOUNDARY_BOUNDARY), by the face identities of    *)
(* the bar complex (GROUP_TATE_FACES) and the pairing of the double sum      *)
(* (GROUP_SUM_PAIRED_CANCEL).                                                *)
(* ========================================================================= *)
(* Part 2 adds the maps on Hhat^k: group_tate_cohomology_map (induced by a   *)
(* G-module homomorphism), group_tate_connecting_map (the connecting map of  *)
(* a short exact sequence), group_tate_cohomology_restriction and            *)
(* group_tate_cohomology_corestriction (in degrees k < 0 restriction is the  *)
(* transfer and corestriction the natural map). It proves the long exact     *)
(* sequence in every degree (GROUP_TATE_COHOMOLOGY_LONG_EXACT_SEQUENCE),     *)
(* from a snake lemma for int-indexed complexes of modules                   *)
(* (MODULE_COMPLEX_EXACTNESS_1, _2, _3) and the commutation of cochain maps  *)
(* with the Tate differential (GROUP_TATE_DIFFERENTIAL_COCHAIN_MAP), and the *)
(* bridges to Algebra's maps in positive degrees.                            *)
(* ========================================================================= *)
(* Part 3 makes restriction and corestriction maps on Hhat^k in every        *)
(* degree. Both commute with the Tate differential                           *)
(* (GROUP_TATE_RESTRICTION_CHAIN_MAP, GROUP_TATE_CORESTRICTION_CHAIN_MAP):   *)
(* in degrees k < 0 the transfer commutes with the homology boundary         *)
(* (GROUP_TATE_TRANSFER_BOUNDARY), in degrees k >= 0 the corestriction       *)
(* formula commutes with the coboundary                                      *)
(* (GROUP_TATE_CORESTRICTION_COBOUNDARY), and the splice at degree -1 and    *)
(* extension by zero follow. So they are r-linear on Hhat^k and send a       *)
(* representative's image into the image class                               *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION, GROUP_TATE_COHOMOLOGY_CORESTRICTION). *)
(* It adds the bridges in degree 0 and the vanishing of Hhat^k(G,M) for      *)
(* coinduced M in every degree (GROUP_TATE_COHOMOLOGY_COINDUCED).            *)
(* ========================================================================= *)
(* Part 4 adds the laws of the maps. Classes: every class contains its       *)
(* select representative and classes sharing an element are equal            *)
(* (GROUP_TATE_COHOMOLOGY_CLASS). The induced maps satisfy                   *)
(* GROUP_TATE_COHOMOLOGY_MAP_ID and GROUP_TATE_COHOMOLOGY_MAP_COMPOSE; the   *)
(* connecting map of complexes is natural for morphisms of short exact       *)
(* sequences (MODULE_COMPLEX_CONNECTING_NATURAL); restriction and            *)
(* corestriction commute with the induced maps                               *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION_MAP, _CORESTRICTION_MAP) and with the  *)
(* connecting maps (GROUP_TATE_COHOMOLOGY_RESTRICTION_CONNECTING,            *)
(* _CORESTRICTION_CONNECTING).                                               *)
(* ========================================================================= *)
(* Part 5 adds the tools for dimension shifting at subgroups. Isomorphic     *)
(* modules have isomorphic Hhat^k (GROUP_TATE_COHOMOLOGY_MAP_ISOMORPHISM),   *)
(* and a short exact sequence with Tate-acyclic middle makes the connecting  *)
(* map an isomorphism (GROUP_TATE_CONNECTING_MAP_ISOMORPHISM). The module    *)
(* coinduced from the trivial subgroup stays acyclic when restricted to any  *)
(* subgroup (GROUP_TATE_COHOMOLOGY_COINDUCED_RESTRICTED), so the dimension   *)
(* shift down (the augmentation kernel, GROUP_COINDUCED_AUGMENTATION) works  *)
(* at every subgroup (GROUP_TATE_DIMENSION_SHIFT_DOWN). With the shifts up   *)
(* (Algebra's group_dimension_shift) and down, cor o res is                  *)
(* multiplication by the index in every degree                               *)
(* (GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION).                        *)
(* ========================================================================= *)
(* Part 6 has the augmentation kernel I_G, taken as the kernel KM of the     *)
(* augmentation of the module coinduced from the trivial subgroup to Z: at   *)
(* every subgroup h, H^1(h, KM) has |h| elements and H^2(h, KM) is trivial   *)
(* (GROUP_COHOMOLOGY_AUGMENTATION_KERNEL).                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 143 of 163 theorems of this file are kept.    *)

needs "FLT/contcohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* The Tate cohomology groups.                                               *)
(* ------------------------------------------------------------------------- *)

(* group_tate_cohomology G M act k: the cocycles of degree k modulo the      *)
(* coboundaries from degree k-1, in the complete complex X j = cochains of   *)
(* degree j (j >= 0) or of degree -j-1 (j < 0).                              *)
(* GROUP_TATE_COHOMOLOGY_POSITIVE: in degrees k >= 1 it is group_cohomology. *)

let group_tate_cohomology = new_definition
 `group_tate_cohomology (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                        (k:int) =
  let X = \j:int. group_cochains G M
                    (if &0 <= j then num_of_int j else num_of_int(--j - &1)) in
  let d = \j:int (f:(num->K)->B).
    if &0 <= j then group_coboundary G M act (num_of_int j) f
    else if j = --(&1)
    then RESTRICTION (group_tuples G 0) (\t. group_module_norm G M act (f t))
    else let m = num_of_int(--j - &1) in
         RESTRICTION (group_tuples G (m - 1))
          (\s. group_mul (FST M)
                (group_sum (FST M) (group_carrier G)
                  (\g. act (group_inv G g)
                           (f (\i. if i = 0 then g else s(i - 1)))))
                (group_mul (FST M)
                  (group_sum (FST M) (1..m - 1)
                    (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                         (group_sum (FST M) (group_carrier G)
                           (\h. f (\l. if l < i - 1 then s l
                                       else if l = i - 1 then h
                                       else if l = i
                                       then group_mul G (group_inv G h)
                                                      (s(i - 1))
                                       else s(l - 1))))))
                  ((if EVEN m then (\x. x) else group_inv (FST M))
                   (group_sum (FST M) (group_carrier G)
                     (\g. f (\l. if l < m - 1 then s l else g)))))) in
  quotient_module
   (subgroup_generated (FST(X k))
      (group_kernel (FST(X k),FST(X(k + &1))) (d k)),
    SND(X k))
   (group_image (FST(X(k - &1)),FST(X k)) (d(k - &1)))`;;

let GROUP_TATE_COHOMOLOGY_POSITIVE = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n.
        ~(n = 0)
        ==> group_tate_cohomology G M act (&n) = group_cohomology G M act n`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; group_tate_cohomology; LET_DEF; LET_END_DEF; group_cohomology; module_on;
    GSYM INT_OF_NUM_ADD; ADD1; INT_ARITH `&0 <= &m + &1 + &1:int /\ &0 <= &m + &1:int`;
    INT_ARITH `(&m + &1) - &1:int = &m`; INT_POS; NUM_OF_INT_OF_NUM] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; NUM_OF_INT_OF_NUM; ETA_AX] THEN
  REWRITE_TAC[group_cocycles; GSYM ADD1; group_coboundaries]);;


(* ------------------------------------------------------------------------- *)
(* Names for the complete complex of a G-module (M,act): bd G m f, the       *)
(* homology boundary of an m-chain f; D G j f, the Tate differential in      *)
(* degree j (the coboundary for j >= 0, the norm for j = -1, bd below);      *)
(* RES G h j c and COR G h j c, the restriction and the corestriction of a   *)
(* cochain of degree j between G and its subgroup h (for j < 0 the transfer  *)
(* and the extension by zero). The proofs below that only pass these terms   *)
(* on take the names from this lemma, keep its equations as an assumption    *)
(* with the label "names" and state their steps with the names; a step that  *)
(* needs what a name stands for unfolds it first.                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TATE_COMPLEX_NAMES = prove
 (`!(M:B group#(A->B->B)) (act:K->B->B).
        ?bd D RES COR.
          (!G m f.
             RESTRICTION (group_tuples G (m - 1))
              (\s. group_mul (FST M)
                    (group_sum (FST M) (group_carrier G)
                      (\g. act (group_inv G g)
                               (f (\i. if i = 0 then g else s(i - 1)))))
                    (group_mul (FST M)
                      (group_sum (FST M) (1..m - 1)
                        (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                             (group_sum (FST M) (group_carrier G)
                               (\h. f (\l. if l < i - 1 then s l
                                           else if l = i - 1 then h
                                           else if l = i
                                           then group_mul G (group_inv G h)
                                                          (s(i - 1))
                                           else s(l - 1))))))
                      ((if EVEN m then (\x. x) else group_inv (FST M))
                       (group_sum (FST M) (group_carrier G)
                         (\g. f (\l. if l < m - 1 then s l else g)))))) =
             bd G m f) /\
          (!G j f.
             (if &0 <= j then group_coboundary G M act (num_of_int j) f
              else if j = --(&1)
              then RESTRICTION (group_tuples G 0)
                    (\t. group_module_norm G M act (f t))
              else bd G (num_of_int(--j - &1)) f) =
             D G j f) /\
          (!G h j c.
             (if &0 <= j
              then RESTRICTION
                    (group_tuples (subgroup_generated G h) (num_of_int j)) c
              else let m = num_of_int(--j - &1) in
                   RESTRICTION (group_tuples (subgroup_generated G h) m)
                    (\w. group_sum (FST M)
                          {X | (!i. i <= m
                                    ==> X i IN {left_coset G g h |g|
                                                g IN group_carrier G}) /\
                               (!i. m < i ==> X i = {})}
                          (\X. act (group_inv G (@g. g IN X 0))
                                   (c (\i. group_mul G (@g. g IN X i)
                                            (group_mul G (w i)
                                              (group_inv G
                                                (@g. g IN X(SUC i))))))))) =
             RES G h j c) /\
          (!G h j c.
             (if &0 <= j
              then let n = num_of_int j in
                   RESTRICTION (group_tuples G n)
                    (\t. group_sum (FST M)
                          {left_coset G g h |g| g IN group_carrier G}
                          (\X. act (@g. g IN left_coset G
                                                (group_tuple_product G n t) X)
                                   (c (\i. group_transfer_element G (t i)
                                            (left_coset G
                                              (group_tuple_product G
                                                (n - SUC i)
                                                (\j. t(SUC i + j))) X)))))
              else let m = num_of_int(--j - &1) in
                   RESTRICTION (group_tuples G m)
                    (\t. if t IN group_tuples (subgroup_generated G h) m
                         then c t else group_id(FST M))) =
             COR G h j c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; GSYM SKOLEM_THM;
              MESON[] `(?y:Z. t = y) <=> T`]);;

(* Takes the names for a module and its action (with a suffix) and keeps     *)
(* their equations as the assumption "names".                                *)

let TATE_NAMES_TAC sfx tms =
  let th = ISPECL tms GROUP_TATE_COMPLEX_NAMES in
  MP_TAC th THEN
  MAP_EVERY (fun v -> DISCH_THEN(X_CHOOSE_THEN
    (mk_var(fst(dest_var v) ^ sfx,type_of v)) MP_TAC))
   (fst(strip_exists(concl th))) THEN
  DISCH_THEN(LABEL_TAC "names");;

(* Rewrites the goal with the equations "names" of the proof (and with       *)
(* ETA_AX, for a name that this leaves under its last bound variable).       *)

let (TATE_FOLD_TAC:tactic) =
  fun (asl,w) ->
    PURE_REWRITE_TAC
     (ETA_AX :: map snd (filter (fun (l,_) -> l = "names") asl)) (asl,w);;

(* Puts back in the goal what the names of the proof stand for, also where   *)
(* a name stands with fewer arguments than its equation has.                 *)

let (TATE_UNFOLD_TAC:tactic) =
  let rec forms th =
    let xs = fst(strip_forall(concl th)) in
    if xs = [] then [SYM th] else
    GSYM th :: forms(GENL (butlast xs) (CONV_RULE(RAND_CONV ETA_CONV)
                      (ABS (last xs) (SPECL xs th)))) in
  fun (asl,w) ->
    PURE_REWRITE_TAC
     (flat(map (fun (l,th) ->
        if l = "names" then flat(map forms (CONJUNCTS th)) else []) asl))
     (asl,w);;

(* The instance of a theorem for the given terms, which are the values of    *)
(* the variables that no hypothesis of the theorem defines. A variable v     *)
(* with a hypothesis !xs. v xs = t becomes t, rewritten with the equations   *)
(* ths (the names of a proof, or none).                                      *)

let (TATE_INSTANCE:thm list->term list->thm->thm) =
  let rec tate_eta tm =
    if not(is_abs tm) then tm else
    let v,b = dest_abs tm in
    let b' = tate_eta b in
    if is_comb b' && rand b' = v && not(free_in v (rator b'))
    then rator b' else mk_abs(v,b') in
  let tate_defined th =
    let vs,bod = strip_forall(concl th) in
    vs,mapfilter (fun h ->
      let xs,e = strip_forall h in
      let v,args = strip_comb(lhs e) in
      if mem v vs && args = xs then v,xs,rhs e else fail())
     (try conjuncts(lhand bod) with Failure _ -> []) in
  fun ths tms th ->
    let fold = PURE_REWRITE_CONV ths in
    let rec tate_choose th =
      let vs,ds = tate_defined th in
      match filter (fun (v,xs,t) ->
              intersect (subtract (frees t) xs) vs = []) ds with
        [] -> th
      | (v,xs,t)::_ ->
          let t' = tate_eta(list_mk_abs(xs,rand(concl(fold t)))) in
          tate_choose(GENL (subtract vs [v]) (INST [t',v] (SPECL vs th))) in
    let vs,ds = tate_defined th in
    let dvs = map (fun (v,_,_) -> v) ds in
    tate_choose(ISPECL tms (GENL (subtract vs dvs @ dvs) (SPECL vs th)));;

(* Assumes the instance of a theorem about the complex for the given terms   *)
(* (TATE_INSTANCE with the names of the proof). Its hypotheses must be       *)
(* assumptions of the goal or equations "names".                             *)

let (TATE_FACT_TAC:thm->term list->tactic) =
  fun th tms (asl,w as gl) ->
    (MP_TAC(TATE_INSTANCE
      (map snd (filter (fun (l,_) -> l = "names") asl)) tms th) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o BETA_RULE)]) gl;;

(* The facts of GROUP_COINDUCED_TRIVIAL_SUBGROUP about the module coinduced  *)
(* from M over r on the group G (it is a group module; its carrier, identity,*)
(* inverse, product and scalar product), under the assumption `module r M`.  *)

let TATE_COINDUCED_FACTS () =
  UNDISCH(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`]
    GROUP_COINDUCED_TRIVIAL_SUBGROUP);;

(* The terms of a lemma on complexes for the complete complexes of M1, M2,   *)
(* M3 over the group g with the maps u and v: the modules of cochains, the   *)
(* differentials (the names D1, D2, D3 of a proof) and the two cochain maps. *)

let TATE_SES_TERMS g =
  map (vsubst [g,`G:K group`])
   [`\j:int. group_cochains (G:K group) (M1:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D1:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. group_cochains (G:K group) (M2:C group#(A->C->C))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D2:K group->int->((num->K)->C)->(num->K)->C) G`;
    `\j:int. group_cochains (G:K group) (M3:D group#(A->D->D))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D3:K group->int->((num->K)->D)->(num->K)->D) G`;
    `\j:int. group_cochain_map (G:K group)
       (if &0 <= j then num_of_int j else num_of_int(--j - &1)) (u:B->C)`;
    `\j:int. group_cochain_map (G:K group)
       (if &0 <= j then num_of_int j else num_of_int(--j - &1)) (v:C->D)`];;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Modules: the kernel of d2 modulo the image of d1 is a module when d2 o d1 *)
(* = 0 (MODULE_QUOTIENT_KERNEL_IMAGE); an isomorphism carrying a pair of     *)
(* submodules to a pair induces an isomorphism of the quotients              *)
(* (MODULE_ISOMORPHISM_SUBQUOTIENTS of Algebra/modules.ml). Sums: inserting  *)
(* an element, and a double sum over (0..n+1) x (0..n) whose terms cancel in *)
(* pairs is 0 (GROUP_SUM_PAIRED_CANCEL, the pattern of                       *)
(* GROUP_COBOUNDARY_DOUBLE_SUM). Signs (if EVEN b then I else inv):          *)
(* membership, sums, inverses, parity and products. Integers: a four-way     *)
(* split of the degree and the arithmetic facts used for negative degrees.   *)

let MODULE_QUOTIENT_KERNEL_IMAGE = prove
 (`!r (X1:B group#(A->B->B)) (X2:B group#(A->B->B)) (X3:B group#(A->B->B))
    d1 d2.
        module r X1 /\ module r X2 /\ module r X3 /\
        module_homomorphism r (X1,X2) d1 /\
        module_homomorphism r (X2,X3) d2 /\
        (!x. x IN group_carrier(FST X1) ==> d2(d1 x) = group_id(FST X3))
        ==> module r (quotient_module
                       (subgroup_generated (FST X2)
                          (group_kernel (FST X2,FST X3) d2),SND X2)
                       (group_image (FST X1,FST X2) d1))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:B group`; `e2:A->B->B`;
    `G3:B group`; `e3:A->B->B`; `d1:B->B`; `d2:B->B`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_SIMP_TAC[SUBMODULE_GROUP_KERNEL];
    ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_GROUP_KERNEL]] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_GROUP_IMAGE];
    REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism]) THEN
    ASM SET_TAC[]]);;

let ABELIAN_GROUP_SUM_INSERT = prove
 (`!G i k (f:K->A).
        abelian_group G /\ FINITE k /\ ~(i IN k) /\ f i IN group_carrier G
        ==> group_sum G (i INSERT k) f = group_mul G (f i) (group_sum G k f)`,
  SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT]);;

let GROUP_SUM_PAIRED_CANCEL = prove
 (`!H n (v:num->num->B).
        abelian_group H /\
        (!k l. k <= SUC n /\ l <= n ==> v k l IN group_carrier H) /\
        (!k l. k <= l /\ l <= n ==> v (SUC l) k = group_inv H (v k l))
        ==> group_sum H (0..SUC n) (\k. group_sum H (0..n) (v k)) =
            group_id H`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{i,j | i IN 0..SUC n /\ j IN 0..n} =
    {k,l | k IN 0..n /\ l IN k..n} UNION
    IMAGE (\(k,l). SUC l,k) {k,l | k IN 0..n /\ l IN k..n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
      IN_NUMSEG; LE_0; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_CASES_TAC `k:num <= l` THENL
       [DISJ1_TAC THEN ASM_ARITH_TAC;
        DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`l:num`; `k - 1:num`] THEN
        ASM_ARITH_TAC];
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `P = {k,l | k IN 0..n /\ l IN k..n}` THEN
  SUBGOAL_THEN `FINITE(P:num#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k l:num. (k,l) IN P <=> k <= l /\ l <= (n:num)`
    ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_NUMSEG] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; NOT_IN_EMPTY; IN_INTER;
                  FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[FORALL_PAIR_THM]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_RESTRICT; ASSUME `FINITE(P:num#num->bool)`; ASSUME `abelian_group(H:B group)`;
      FORALL_PAIR_THM; o_THM] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
  REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
  ASM_SMT_TAC[GROUP_MUL_RINV]);;

let GROUP_SIGN_IN_CARRIER = prove
 (`!H b (x:A).
        x IN group_carrier H
        ==> (if EVEN b then (\x. x) else group_inv H) x IN group_carrier H`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]);;

let GROUP_SIGN_GROUP_SUM = prove
 (`!H b k (z:I->A).
        abelian_group H /\ FINITE k /\
        (!i. i IN k ==> z i IN group_carrier H)
        ==> (if EVEN b then (\x. x) else group_inv H) (group_sum H k z) =
            group_sum H k
              (\i. (if EVEN b then (\x. x) else group_inv H) (z i))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[ABELIAN_GROUP_SUM_INV;
    FINITE_RESTRICT]);;

let GROUP_SIGN_INV = prove
 (`!H b (x:A).
        group_inv H ((if EVEN b then (\x. x) else group_inv H) x) =
        (if EVEN b then (\x. x) else group_inv H) (group_inv H x)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let GROUP_SIGN_SUC = prove
 (`!H b (x:A).
        x IN group_carrier H
        ==> (if EVEN (SUC b) then (\x. x) else group_inv H) x =
            group_inv H ((if EVEN b then (\x. x) else group_inv H) x)`,
  ASM_SMT_TAC[EVEN; GROUP_INV_INV]);;

let GROUP_SIGN_SWAP = prove
 (`!H a b (x:A).
        (if EVEN a then (\x. x) else group_inv H)
          ((if EVEN b then (\x. x) else group_inv H) x) =
        (if EVEN b then (\x. x) else group_inv H)
          ((if EVEN a then (\x. x) else group_inv H) x)`,
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC[]);;

let GROUP_SIGN_MUL = prove
 (`!H b (x:A) y.
        abelian_group H /\ x IN group_carrier H /\ y IN group_carrier H
        ==> (if EVEN b then (\x. x) else group_inv H) (group_mul H x y) =
            group_mul H ((if EVEN b then (\x. x) else group_inv H) x)
                        ((if EVEN b then (\x. x) else group_inv H) y)`,
  ASM_SMT_TAC[GROUP_INV_MUL; abelian_group]);;

let GROUP_SIGN_SMUL = prove
 (`!r G (e:A->B->B) b c x.
        module r (G,e) /\ c IN ring_carrier r /\ x IN group_carrier G
        ==> (if EVEN b then (\x. x) else group_inv G) (e c x) =
            e c ((if EVEN b then (\x. x) else group_inv G) x)`,
  ASM_SMT_TAC[MODULE_SMUL_INV]);;

let GROUP_TATE_INT_CASES = prove
 (`!k:int. (?n. k = &(SUC n)) \/ k = &0 \/ k = --(&1) \/
   (?n. k = --(&(n + 2)))`,
  GEN_TAC THEN DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `k:int` INT_IMAGE) THENL
   [ASM_SMT_TAC[num_CASES];
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:num` SUBST1_TAC)
     (SPEC `m:num` num_CASES) THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[INT_NEG_0];
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `q:num` SUBST1_TAC)
       (SPEC `p:num` num_CASES) THENL
       [DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[GSYM ONE];
        ASM_SMT_TAC[]]]]);;

let GROUP_TATE_INT_FACTS = prove
 (`(!n. -- &(n + 2) + &1 + &1:int = -- &n) /\
   (!n. -- &(n + 2) + &1:int = -- &(n + 1)) /\
   (!n. ~(&0:int <= -- &(n + 2))) /\
   (!n. ~(&0:int <= -- &(n + 1))) /\
   (!n. ~(-- &(n + 2):int = -- &1)) /\
   (!n. --(-- &(n + 2)) - &1:int = &(n + 1)) /\
   (!n. --(-- &(n + 1)) - &1:int = &n) /\
   (!p. ~(&0:int <= -- &(SUC p))) /\
   (!p. --(-- &(SUC p)) - &1:int = &p) /\
   (!p. ~(&0:int <= -- &(SUC p + 1))) /\
   (!p. ~(-- &(SUC p + 1):int = -- &1)) /\
   (!p. --(-- &(SUC p + 1)) - &1:int = &(SUC p))`,
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* Cochains, tuples and the faces of the bar complex.                        *)
(* ------------------------------------------------------------------------- *)

(* Cochains of degree 0 are the constants, so evaluation is an isomorphism   *)
(* onto M (MODULE_ISOMORPHISM_GROUP_COCHAINS_0). The faces E i f s of a      *)
(* chain f at an (n)-tuple s: for i = 0 the sum over g of g^-1 f(g,s), for i *)
(* >= 1 the sum over h of f with h and h^-1 s(i-1) inserted at i-1, i (the   *)
(* last face reads entries beyond the tuple, which f ignores). They commute  *)
(* as the faces of the bar complex (GROUP_TATE_FACES), are linear in f over  *)
(* signed sums (GROUP_TATE_FACE_LINEAR), additive and r-linear               *)
(* (GROUP_TATE_FACE_ADD_SMUL), and depend only on f over the tuples          *)
(* (GROUP_TATE_FACE_CONG). The tactics below are local to these proofs.      *)

let MODULE_ISOMORPHISM_GROUP_COCHAINS_0 = prove
 (`!r (G:K group) (M:B group#(A->B->B)).
        module r M
        ==> module_isomorphism r (group_cochains G M 0,M) (\c. c ARB)`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `0`] GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `0`]
     MODULE_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  ASSUM_LIST(fun ths -> ASM_REWRITE_TAC(mapfilter (MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM)
     (ths @ mapfilter (MATCH_MP GROUP_MODULE_IMP_MODULE) ths) @ [module_homomorphism;
                  GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE])) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; LT;
              MESON[IN; EXTENSIONAL_UNIV]
                `!f:(num->K)->B. f IN EXTENSIONAL (:num->K)`] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    MESON_TAC[];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC `\t:num->K. (y:B)` THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[FUN_EQ_THM]]));;

let GROUP_TUPLES_CONS = prove
 (`!G n g (s:num->K).
        g IN group_carrier G /\ s IN group_tuples G n
        ==> (\i. if i = 0 then g else s(i - 1)) IN group_tuples G (SUC n)`,
  ASM_SMT_TAC[IN_GROUP_TUPLES]);;

let GROUP_TUPLES_INSERT = prove
 (`!G n i h (s:num->K).
        1 <= i /\ i <= SUC n /\ h IN group_carrier G /\ s IN group_tuples G n
        ==> (\l. if l < i - 1 then s l
                 else if l = i - 1 then h
                 else if l = i then group_mul G (group_inv G h) (s(i - 1))
                 else s(l - 1)) IN group_tuples G (SUC n)`,
  ASM_SMT_TAC[IN_GROUP_TUPLES; GROUP_MUL; GROUP_INV]);;

let GROUP_MODULE_ACT_GROUP_SUM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g k (x:I->B).
        group_module r G M act /\ g IN group_carrier G /\ FINITE k /\
        (!i. i IN k ==> x i IN group_carrier(FST M))
        ==> act g (group_sum (FST M) k x) =
            group_sum (FST M) k (\i. act g (x i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `(act:K->B->B) g`; `k:I->bool`; `x:I->B`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]);;

let TATE_TUPLE_TAC =
  REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `ll:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;;

let TATE_FM_TAC =
  FIRST_ASSUM(fun th ->
    let c = snd(strip_forall(concl th)) in
    if is_imp c && (try fst(dest_const(fst(strip_comb(rand c)))) = "IN" &&
                        (try fst(dest_var(fst(strip_comb(lhand(rand c))))) = "f"
                         with _ -> false)
                    with _ -> false)
    then MATCH_MP_TAC th else NO_TAC);;

let TATE_ACT_TAC =
  FIRST_ASSUM(fun th ->
    let c = snd(strip_forall(concl th)) in
    if is_imp c &&
       (try let l = lhand(rand c) in
            fst(dest_const(fst(strip_comb(rand c)))) = "IN" &&
            fst(dest_var(fst(strip_comb l))) = "act" &&
            length(snd(strip_comb l)) = 2
        with _ -> false)
    then MATCH_MP_TAC th else NO_TAC);;

let TATE_MEM_TAC =
  REPEAT(TATE_ACT_TAC THEN CONJ_TAC THENL
          [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC]) THEN
  TATE_FM_TAC THEN TATE_TUPLE_TAC;;

let TATE_ACTSUM_TAC =
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) GROUP_MODULE_ACT_GROUP_SUM
                          (lhs w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    BETA_TAC THEN TATE_MEM_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])];;

let TATE_SWAP_TAC =
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP
                          (lhs w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN TATE_MEM_TAC;
    DISCH_THEN SUBST1_TAC];;

let tate_numfact tm =
  let c = if is_neg tm then rand tm else tm in
  (is_eq c || is_binary "<" c || is_binary "<=" c) &&
  (try type_of(lhand c) = `:num` with _ -> false);;

let TATE_KEEP_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if tate_numfact(concl th) then NO_TAC else K ALL_TAC th));;

let TATE_IDX_TAC =
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
         TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC)) THEN
  TRY(REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC);;

let TATE_SMEM_TAC =
  W(fun (asl,w) ->
    let ts = setify(find_terms
                      (fun t -> is_comb t && rator t = `s:num->K`) w) in
    MAP_EVERY (fun t ->
      TRY(SUBGOAL_THEN (mk_comb(mk_comb(`(IN):K->(K->bool)->bool`, t),
                                `group_carrier(G:K group)`)) ASSUME_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC])) ts);;

let TATE_LCASES_TAC =
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `l1:num` SUBST_ALL_TAC)
    (SPEC `l:num` num_CASES) THEN
  TRY(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `l2:num` SUBST_ALL_TAC)
        (SPEC `l1:num` num_CASES)) THEN
  REWRITE_TAC[SUC_SUB1; NOT_SUC; SUB_0];;

let TATE_FDEP_TAC =
  FIRST_ASSUM(fun th ->
    let c = snd(strip_forall(concl th)) in
    if is_imp c && is_eq(rand c) &&
       (try fst(dest_var(fst(strip_comb(lhs(rand c))))) = "f" with _ -> false)
    then MATCH_MP_TAC th else NO_TAC);;

let TATE_AGREE_LEAF_TAC =
  TATE_FDEP_TAC THEN X_GEN_TAC `ll:num` THEN DISCH_TAC THEN BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  TRY AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;;

let TATE_NODEFS tac =
  REMOVE_THEN "bd" (fun b -> REMOVE_THEN "E" (fun e ->
    tac THEN LABEL_TAC "E" e THEN LABEL_TAC "bd" b));;

let GROUP_TATE_FACES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (E:num->((num->K)->B)->(num->K)->B) (f:(num->K)->B) n s a b.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!i (f:(num->K)->B) (s:num->K).
           E i f s =
           if i = 0
           then group_sum (FST M) (group_carrier G)
                 (\g. act (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST M) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        (!t. t IN group_tuples G (SUC(SUC n))
             ==> f t IN group_carrier(FST M)) /\
        (!t t'. (!i. i < SUC(SUC n) ==> t i = t' i) ==> f t = f t') /\
        s IN group_tuples G n /\ a < b /\ b <= SUC(SUC n)
        ==> E a (E b f) s = E (b - 1) (E a f) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_TUPLES]) THEN
  ASM_CASES_TAC `a = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_CASES_TAC `b = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      (ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) THEN
    (W(fun (_,w) -> TRANS_TAC EQ_TRANS
     (let gs = lhs w in
      let (g, body) = dest_abs(rand gs) in
      let inner = rand body in
      let (h, ib) = dest_abs(rand inner) in
      let ib' = mk_comb(rator body, ib) in
      mk_comb(rator gs, mk_abs(g, mk_comb(rator inner, mk_abs(h, ib'))))) ) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN TATE_ACTSUM_TAC;
    ALL_TAC]) THEN
    (TATE_SWAP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
  W(fun (_,w) -> TRANS_TAC EQ_TRANS
     (let gs = lhs w in
      let (g, body) = dest_abs(rand gs) in
      let inner = rand body in
      let (g', ib) = dest_abs(rand inner) in
      let ib' = mk_comb(rator body, ib) in
      mk_comb(rator gs,
              mk_abs(g, mk_comb(rator inner, mk_abs(g', ib'))))) ) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN TATE_ACTSUM_TAC;
    ALL_TAC] THEN
  TATE_SWAP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  CONV_TAC SYM_CONV THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`G:K group`; `FST(M:B group#(A->B->B))`; `h:K`;
                                 rand(lhs w)] GROUP_SUM_LEFT_TRANSLATE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  BETA_TAC) THEN
    (W(fun (_,w) -> let t1 = rand(rand(lhs w)) and t2 =
       rand(rand(rand(rhs w))) in
     SUBGOAL_THEN (mk_eq(t1,t2)) SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:num` THEN TATE_LCASES_TAC THEN
    TATE_IDX_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  W(fun (_,w) -> SUBGOAL_THEN
      (mk_comb(mk_comb(`(IN):B->(B->bool)->bool`, rand(rand(rhs w))),
                                      `group_carrier(FST(M:B
                                                           group#(A->B->B)))`))
                                                             ASSUME_TAC) THENL
   [TATE_MEM_TAC; ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV]]);
      SUBGOAL_THEN `?b0. b = SUC(SUC b0)` (X_CHOOSE_THEN `b0:num` SUBST_ALL_TAC)
      THENL [EXISTS_TAC `b - 2` THEN ASM_ARITH_TAC; REWRITE_TAC[SUC_SUB1]] THEN
      (ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1]) THEN
    (W(fun (_,w) -> TRANS_TAC EQ_TRANS
     (let gs = lhs w in
      let (g, body) = dest_abs(rand gs) in
      let inner = rand body in
      let (h, ib) = dest_abs(rand inner) in
      let ib' = mk_comb(rator body, ib) in
      mk_comb(rator gs, mk_abs(g, mk_comb(rator inner, mk_abs(h, ib'))))) ) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN TATE_ACTSUM_TAC;
    TATE_SWAP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:num` THEN
    TATE_KEEP_ARITH_TAC THEN TATE_LCASES_TAC THEN TATE_IDX_TAC])];
    SUBGOAL_THEN `?a0. a = SUC a0` (X_CHOOSE_THEN `a0:num` SUBST_ALL_TAC)
    THENL [EXISTS_TAC `a - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `b = SUC(SUC a0)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[SUC_SUB1] THEN
      (ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  CONV_TAC SYM_CONV THEN TATE_SWAP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`G:K group`; `FST(M:B group#(A->B->B))`; `x:K`;
                                 rand(lhs w)] GROUP_SUM_LEFT_TRANSLATE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  BETA_TAC) THEN
    (FIRST_ASSUM(fun th -> if
                   (try
        fst(dest_var(fst(strip_comb(lhs(snd(dest_imp(snd(strip_forall(concl
                                        th))))))))) = "f" with _ -> false) then
                                        MATCH_MP_TAC th else NO_TAC) THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (s:num->K) i IN group_carrier G` MP_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x:K) IN group_carrier G /\ (y:K) IN group_carrier G`
    MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TATE_KEEP_ARITH_TAC THEN REPEAT DISCH_TAC THEN
  TATE_LCASES_TAC THEN TATE_IDX_TAC THEN TATE_SMEM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV;
               GROUP_INV_MUL; GROUP_MUL]);
      SUBGOAL_THEN `?b0. b = SUC(SUC b0)` (X_CHOOSE_THEN `b0:num` SUBST_ALL_TAC)
      THENL [EXISTS_TAC `b - 2` THEN ASM_ARITH_TAC; REWRITE_TAC[SUC_SUB1]] THEN
      (ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  TATE_SWAP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
  BETA_TAC) THEN
    (AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:num` THEN
  TATE_KEEP_ARITH_TAC THEN TATE_LCASES_TAC THEN TATE_IDX_TAC)]]);;

let GROUP_TATE_FACE_LINEAR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (E:num->((num->K)->B)->(num->K)->B) a (ph:num->(num->K)->B) k s.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!i (f:(num->K)->B) (s:num->K).
           E i f s =
           if i = 0
           then group_sum (FST M) (group_carrier G)
                 (\g. act (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST M) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        FINITE k /\
        (!b t. b IN k ==> ph b t IN group_carrier(FST M))
        ==> E a (\t. group_sum (FST M) k
                      (\b. (if EVEN b then (\x. x) else group_inv (FST M))
                           (ph b t))) s =
            group_sum (FST M) k
              (\b. (if EVEN b then (\x. x) else group_inv (FST M))
                   (E a (ph b) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
     (\g. group_sum (FST M) k
       (\b. (if EVEN b then (\x. x) else group_inv (FST M))
            ((act:K->B->B) (group_inv G g)
              ((ph:num->(num->K)->B) b
                 (\j. if j = 0 then g else (s:num->K)(j - 1))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    W(fun (_,w) ->
        MP_TAC(PART_MATCH (lhand o rand)
                 GROUP_MODULE_ACT_GROUP_SUM (lhs w))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GROUP_SIGN_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[GROUP_INV];
    ALL_TAC] THEN
  W(fun (_,w) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP (lhs w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_SIGN_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GROUP_SIGN_GROUP_SUM; GROUP_INV];
    W(fun (_,w) ->
        MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP (lhs w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_SIGN_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GROUP_SIGN_GROUP_SUM]]);;

let GROUP_TATE_FACE_CONG = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B)
    (E:num->((num->K)->B)->(num->K)->B) (u:(num->K)->B) u' n s a.
        (!i (f:(num->K)->B) (s:num->K).
           E i f s =
           if i = 0
           then group_sum (FST M) (group_carrier G)
                 (\g. act (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST M) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        s IN group_tuples G n /\ a <= SUC n /\
        (!t. t IN group_tuples G (SUC n) ==> u t = u' t)
        ==> E a u s = E a u' s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `x:K` THEN
  DISCH_TAC THEN BETA_TAC THENL
   [ASM_SMT_TAC[GROUP_TUPLES_CONS];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_TUPLES_INSERT THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

let GROUP_TATE_FACE_ADD_SMUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (E:num->((num->K)->B)->(num->K)->B) a (x:(num->K)->B) y n s.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!i (f:(num->K)->B) (s:num->K).
           E i f s =
           if i = 0
           then group_sum (FST M) (group_carrier G)
                 (\g. act (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST M) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        s IN group_tuples G n /\ a <= SUC n /\
        (!t. t IN group_tuples G (SUC n)
             ==> x t IN group_carrier(FST M) /\ y t IN group_carrier(FST M))
        ==> E a (\t. group_mul (FST M) (x t) (y t)) s =
            group_mul (FST M) (E a x s) (E a y s) /\
            !c. c IN ring_carrier r
                ==> E a (\t. SND M c (x t)) s = SND M c (E a x s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `!g. g IN group_carrier G
                    ==> (\i. if i = 0 then g else (s:num->K)(i - 1)) IN
                        group_tuples G (SUC n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_TUPLES_CONS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G /\ ~(a = 0)
        ==> (\l. if l < a - 1 then (s:num->K) l
                 else if l = a - 1 then h
                 else if l = a then group_mul G (group_inv G h) (s(a - 1))
                 else s(l - 1)) IN group_tuples G (SUC n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_TUPLES_INSERT THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
   [W(fun (_,w) ->
        MP_TAC(PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL (rhs w))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; GROUP_INV];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                                  `FST(M:B group#(A->B->B))`;
                                   `SND(M:B group#(A->B->B)) (c:A)`;
                                   `group_carrier(G:K group)`;
                                   rand(rand(rhs w))]
                                     GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV; GROUP_HOMOMORPHISM_MODULE_SMUL];
        DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; o_THM; GROUP_INV]];
    CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                                  `FST(M:B group#(A->B->B))`;
                                   `SND(M:B group#(A->B->B)) (c:A)`;
                                   `group_carrier(G:K group)`;
                                   rand(rand(rhs w))]
                                     GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_HOMOMORPHISM_MODULE_SMUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; o_THM]]]);;


(* ------------------------------------------------------------------------- *)
(* The boundary of inhomogeneous chains.                                     *)
(* ------------------------------------------------------------------------- *)

(* bd m f, the definition's differential in degree -m-1 <= -2, is the        *)
(* alternating sum of the faces E 0 .. E m (GROUP_TATE_BOUNDARY_UNIFORM),    *)
(* lands in the chains of degree m-1 (GROUP_TATE_BOUNDARY_IN_COCHAINS), is   *)
(* r-linear (MODULE_HOMOMORPHISM_GROUP_TATE_BOUNDARY) and squares to 0       *)
(* (GROUP_TATE_BOUNDARY_BOUNDARY).                                           *)

let GROUP_TATE_BOUNDARY_UNIFORM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (E:num->((num->K)->B)->(num->K)->B)
    (bd:num->((num->K)->B)->(num->K)->B) (f:(num->K)->B) m.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!i (f:(num->K)->B) (s:num->K).
           E i f s =
           if i = 0
           then group_sum (FST M) (group_carrier G)
                 (\g. act (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST M) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        (!m (f:(num->K)->B).
           bd m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        (!t. t IN group_tuples G m ==> f t IN group_carrier(FST M)) /\
        (!t t'. (!i. i < m ==> t i = t' i) ==> f t = f t') /\
        1 <= m
        ==> !s. s IN group_tuples G (m - 1)
                ==> bd m f s =
                    group_sum (FST M) (0..m)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (E i f s))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `0..m = 0 INSERT (1..m) /\ 1..m = m INSERT (1..m-1)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION]) THEN
  (SUBGOAL_THEN
     `!i. (if EVEN i then (\x:B. x) else group_inv (FST(M:B group#(A->B->B))))
                     (E i (f:(num->K)->B) (s:num->K)) IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_SUM];
    ALL_TAC] THEN
  W(fun (_,w) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_INSERT (rhs w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; IN_NUMSEG];
    DISCH_THEN SUBST1_TAC]) THEN
  (W(fun (_,w) ->
       MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_INSERT
                (rand(rhs w)))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; IN_NUMSEG];
    DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[EVEN] THEN
  SUBGOAL_THEN `~(m = 0)` (fun th -> REWRITE_TAC[th]) THENL
  [ASM_ARITH_TAC; ALL_TAC] THEN
  AP_TERM_TAC) THEN
  (W(fun (_,w) ->
    let l1 = lhand(lhs w) and l2 = rand(lhs w) and r1 = lhand(rhs w) and r2 =
    rand(rhs w) in
    SUBGOAL_THEN (mk_eq(r2,l1)) SUBST1_TAC THENL
     [ASM_SMT_TAC[GROUP_SUM_EQ; IN_NUMSEG];
      SUBGOAL_THEN (mk_eq(r1,l2)) SUBST1_TAC THENL
       [AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[];
        ALL_TAC]]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group]) THEN
  CONJ_TAC THEN TRY(COND_CASES_TAC) THEN REWRITE_TAC[GROUP_SUM] THEN
  MATCH_MP_TAC GROUP_INV THEN REWRITE_TAC[GROUP_SUM]));;

let GROUP_TATE_BOUNDARY_IN_COCHAINS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (bd:num->((num->K)->B)->(num->K)->B) f m.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!m (f:(num->K)->B).
           bd m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        1 <= m /\ f IN group_carrier(FST(group_cochains G M m))
        ==> bd m f IN group_carrier(FST(group_cochains G M (m - 1)))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(fun th ->
    if is_comb(concl th) && (try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module" with _ -> false)
    then RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
         REWRITE_TAC[IN_GROUP_COCHAINS]
    else NO_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GROUP_SIGN_IN_CARRIER; GROUP_SUM];
    ALL_TAC]) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN TATE_AGREE_LEAF_TAC;
    BINOP_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
      BETA_TAC THEN TATE_AGREE_LEAF_TAC;
      ASM_SIMP_TAC[]]]));;

let GROUP_TATE_BOUNDARY_BOUNDARY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (bd:num->((num->K)->B)->(num->K)->B) f m.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!m (f:(num->K)->B).
           bd m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        2 <= m /\ f IN group_carrier(FST(group_cochains G M m))
        ==> bd (m - 1) (bd m f) =
            group_id(FST(group_cochains G M (m - 1 - 1)))`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bd") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `?n. m = SUC(SUC n)` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `m - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1] THEN
  SUBGOAL_THEN
   `?E:num->((num->K)->B)->(num->K)->B. !i (f:(num->K)->B) (s:num->K). E i f s
    = if i = 0 then group_sum (FST(M:B group#(A->B->B)))
    (group_carrier (G:K group)) (\g. (act:K->B->B) (group_inv G g)
    (f (\j. if j = 0 then g else s(j - 1)))) else group_sum (FST M)
    (group_carrier G) (\h. f (\l. if l < i - 1 then s l else if l = i - 1 then
    h else if l = i then group_mul G (group_inv G h) (s(i - 1)) else
    s(l - 1)))`
  (X_CHOOSE_THEN `E:num->((num->K)->B)->(num->K)->B` (LABEL_TAC "E")) THENL
   [EXISTS_TAC `\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
                (FST(M:B group#(A->B->B))) (group_carrier (G:K group)) (\g.
                (act:K->B->B) (group_inv G g)
                (f (\j. if j = 0 then g else s(j - 1)))) else group_sum (FST M)
                (group_carrier G) (\h. f (\l. if l < i - 1 then s l else if l =
                i - 1 then h else if l = i then group_mul G (group_inv G h)
                (s(i - 1)) else s(l - 1)))` THEN
    REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `SUC(SUC n)`;
                  `f:(num->K)->B`] IN_GROUP_COCHAINS) THEN
  DISCH_THEN(fun th ->
               MP_TAC(EQ_MP th
                        (ASSUME `f IN
                                 group_carrier(FST(group_cochains (G:K group)
                                      (M:B group#(A->B->B))
                                      (SUC(SUC n))))`))) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `bd:num->((num->K)->B)->(num->K)->B`; `f:(num->K)->B`; `SUC(SUC n)`]
   GROUP_TATE_BOUNDARY_IN_COCHAINS) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC(SUC n)`]; REWRITE_TAC[SUC_SUB1]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `SUC n`;
                 `(bd:num->((num->K)->B)->(num->K)->B) (SUC(SUC n)) f`]
   IN_GROUP_COCHAINS) THEN
  DISCH_THEN(fun th ->
               MP_TAC(EQ_MP th
                        (ASSUME `(bd:num->((num->K)->B)->(num->K)->B)
                                   (SUC(SUC n)) f IN
                                   group_carrier(FST(group_cochains (G:K group)
                                      (M:B group#(A->B->B)) (SUC n)))`))) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `E:num->((num->K)->B)->(num->K)->B`; `bd:num->((num->K)->B)->(num->K)->B`;
    `f:(num->K)->B`; `SUC(SUC n)`] GROUP_TATE_BOUNDARY_UNIFORM) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC(SUC n)`]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "uf") THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `E:num->((num->K)->B)->(num->K)->B`;
                 `bd:num->((num->K)->B)->(num->K)->B`;
                 `(bd:num->((num->K)->B)->(num->K)->B) (SUC(SUC n)) f`;
                 `SUC n`] GROUP_TATE_BOUNDARY_UNIFORM) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ug")) THEN
  (REWRITE_TAC[GROUP_COCHAINS; FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
  ASM_CASES_TAC `(s:num->K) IN group_tuples G n` THENL
   [ALL_TAC;
    USE_THEN "bd" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION; SUC_SUB1]] THEN
  USE_THEN "ug"
    (fun th -> REWRITE_TAC[MATCH_MP th
                             (ASSUME `(s:num->K) IN group_tuples G n`)]) THEN
  REWRITE_TAC[RESTRICTION; ASSUME `(s:num->K) IN group_tuples G n`]) THEN
  (TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (0..SUC n)
     (\a. (if EVEN a then (\x. x) else group_inv (FST M))
          (group_sum (FST M) (0..SUC(SUC n))
            (\b. (if EVEN b then (\x. x) else group_inv (FST M))
                 ((E:num->((num->K)->B)->(num->K)->B) a (E b (f:(num->K)->B))
                    (s:num->K)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `(E:num->((num->K)->B)->(num->K)->B) a
        (\t. group_sum (FST(M:B group#(A->B->B))) (0..SUC(SUC n))
               (\b. (if EVEN b then (\x. x) else group_inv (FST M))
                    (E b (f:(num->K)->B) t))) (s:num->K)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_TATE_FACE_CONG THEN
      ASM_SMT_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
        `E:num->((num->K)->B)->(num->K)->B`; `a:num`;
        `\b t. (E:num->((num->K)->B)->(num->K)->B) b (f:(num->K)->B) t`;
        `0..SUC(SUC n)`; `s:num->K`] GROUP_TATE_FACE_LINEAR) THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[FINITE_NUMSEG; GROUP_SUM]];
    ALL_TAC]) THEN
  (TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (0..SUC n)
     (\a. group_sum (FST M) (0..SUC(SUC n))
            (\b. (if EVEN a then (\x. x) else group_inv (FST M))
                 ((if EVEN b then (\x. x) else group_inv (FST M))
                  ((E:num->((num->K)->B)->(num->K)->B) a (E b (f:(num->K)->B))
                     (s:num->K)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MATCH_MP_TAC GROUP_SIGN_GROUP_SUM THEN
    ASM_SMT_TAC[FINITE_NUMSEG; GROUP_SIGN_IN_CARRIER; GROUP_SUM];
    ALL_TAC] THEN
  W(fun (_,w) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP (lhs w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; GROUP_SIGN_IN_CARRIER; GROUP_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_PAIRED_CANCEL THEN TATE_NODEFS(ASM_REWRITE_TAC[]) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SIGN_IN_CARRIER; GROUP_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `E:num->((num->K)->B)->(num->K)->B`; `f:(num->K)->B`; `n:num`;
                 `s:num->K`; `k:num`; `SUC l`] GROUP_TATE_FACES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[SUC_SUB1] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
    `(E:num->((num->K)->B)->(num->K)->B) l (E k (f:(num->K)->B)) (s:num->K)
                IN group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM];
    ALL_TAC] THEN
  TATE_NODEFS(ASM_SIMP_TAC[GROUP_SIGN_SUC]) THEN
  REWRITE_TAC[GSYM GROUP_SIGN_INV] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GROUP_SIGN_SWAP]));;

let MODULE_HOMOMORPHISM_GROUP_TATE_BOUNDARY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (bd:num->((num->K)->B)->(num->K)->B) m.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!m (f:(num->K)->B).
           bd m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        1 <= m
        ==> module_homomorphism r
             (group_cochains G M m,group_cochains G M (m - 1)) (bd m)`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bd") ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `?n. m = SUC n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `m - 1` THEN ASM_ARITH_TAC; REWRITE_TAC[SUC_SUB1]] THEN
  SUBGOAL_THEN
   `?E:num->((num->K)->B)->(num->K)->B. !i (f:(num->K)->B) (s:num->K). E i f s
    = if i = 0 then group_sum (FST(M:B group#(A->B->B)))
    (group_carrier (G:K group)) (\g. (act:K->B->B) (group_inv G g)
    (f (\j. if j = 0 then g else s(j - 1)))) else group_sum (FST M)
    (group_carrier G) (\h. f (\l. if l < i - 1 then s l else if l = i - 1 then
    h else if l = i then group_mul G (group_inv G h) (s(i - 1)) else
    s(l - 1)))`
  (X_CHOOSE_THEN `E:num->((num->K)->B)->(num->K)->B` (LABEL_TAC "E")) THENL
   [EXISTS_TAC `\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
                (FST(M:B group#(A->B->B))) (group_carrier (G:K group)) (\g.
                (act:K->B->B) (group_inv G g)
                (f (\j. if j = 0 then g else s(j - 1)))) else group_sum (FST M)
                (group_carrier G) (\h. f (\l. if l < i - 1 then s l else if l =
                i - 1 then h else if l = i then group_mul G (group_inv G h)
                (s(i - 1)) else s(l - 1)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    GSYM CONJ_ASSOC] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_TATE_BOUNDARY_IN_COCHAINS; SUC_SUB1];
    ALL_TAC]) THEN
  (STRIP_ASSUME_TAC(SPEC_ALL GROUP_COCHAINS) THEN
  STRIP_ASSUME_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `SUC n`]
   GROUP_COCHAINS) THEN
  SUBGOAL_THEN
   `!z:(num->K)->B. z IN group_carrier(FST(group_cochains (G:K group)
    (M:B group#(A->B->B)) (SUC n))) ==> !s. s IN group_tuples G n ==> bd
    (SUC n) z s = group_sum (FST M) (0..SUC n) (\i. (if EVEN i then (\x. x)
    else group_inv (FST M)) ((E:num->((num->K)->B)->(num->K)->B) i z s))`
  (LABEL_TAC "u") THENL
   [X_GEN_TAC `z:(num->K)->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `E:num->((num->K)->B)->(num->K)->B`;
      `bd:num->((num->K)->B)->(num->K)->B`; `z:(num->K)->B`; `SUC n`]
     GROUP_TATE_BOUNDARY_UNIFORM) THEN
    ASM_SMT_TAC[SUC_SUB1; IN_GROUP_COCHAINS];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x y (s:num->K) i.
      x IN group_carrier(FST(group_cochains (G:K group)
                               (M:B group#(A->B->B)) (SUC n))) /\
      y IN group_carrier(FST(group_cochains G M (SUC n))) /\
      s IN group_tuples G n /\ i <= SUC n
      ==> (E:num->((num->K)->B)->(num->K)->B) i
            (group_mul (FST(group_cochains G M (SUC n))) x y) s =
          group_mul (FST M) (E i x s) (E i y s)`
  (LABEL_TAC "Eadd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `E:num->((num->K)->B)->(num->K)->B`;
      `group_mul (FST(group_cochains (G:K group) (M:B group#(A->B->B)) (SUC n)))
         (x:(num->K)->B) y`;
      `\t. group_mul (FST(M:B group#(A->B->B))) ((x:(num->K)->B) t) (y t)`;
      `n:num`; `s:num->K`; `i:num`] GROUP_TATE_FACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[GROUP_TATE_FACE_ADD_SMUL; IN_GROUP_COCHAINS];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x (c:A) (s:num->K) i. x IN group_carrier(FST(group_cochains (G:K group)
    (M:B group#(A->B->B)) (SUC n))) /\ c IN ring_carrier r /\ s IN group_tuples
    G n /\ i <= SUC n ==> (E:num->((num->K)->B)->(num->K)->B) i
    (SND (group_cochains G M (SUC n)) c x) s = SND M c (E i x s)`
  (LABEL_TAC "Esmul") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `E:num->((num->K)->B)->(num->K)->B`;
      `SND (group_cochains (G:K group) (M:B group#(A->B->B)) (SUC n)) (c:A)
         (x:(num->K)->B)`;
      `\t. SND (M:B group#(A->B->B)) (c:A) ((x:(num->K)->B) t)`; `n:num`;
      `s:num->K`; `i:num`] GROUP_TATE_FACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `E:num->((num->K)->B)->(num->K)->B`; `i:num`; `x:(num->K)->B`;
      `x:(num->K)->B`; `n:num`; `s:num->K`] GROUP_TATE_FACE_ADD_SMUL) THEN
    ASM_SMT_TAC[IN_GROUP_COCHAINS];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST(group_cochains (G:K group) (M:B group#(A->B->B)) (SUC n)))
        x y IN
      group_carrier(FST(group_cochains G M (SUC n)))` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) =
        `group_mul (FST(group_cochains (G:K group) (M:B group#(A->B->B)) n))`
      then GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th] else NO_TAC) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
    ASM_CASES_TAC `(s:num->K) IN group_tuples G n` THENL
     [ALL_TAC;
      USE_THEN "bd" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[RESTRICTION; SUC_SUB1]] THEN
    REWRITE_TAC[RESTRICTION; ASSUME `(s:num->K) IN group_tuples G n`] THEN
    USE_THEN "u" (fun th ->
      let sm = ASSUME `(s:num->K) IN group_tuples G n` in
      let ins t = MP (SPEC `s:num->K` (MATCH_MP th (ASSUME t))) sm in
      REWRITE_TAC[ins
                    `group_mul (FST(group_cochains (G:K group)
                                      (M:B group#(A->B->B)) (SUC n))) x y IN
      group_carrier(FST(group_cochains G M (SUC n)))`;
                  ins `(x:(num->K)->B) IN
                       group_carrier(FST(group_cochains (G:K group)
                                           (M:B group#(A->B->B)) (SUC n)))`;
                  ins `(y:(num->K)->B) IN
                       group_carrier(FST(group_cochains (G:K group)
                                           (M:B group#(A->B->B))
                                             (SUC n)))`]) THEN
    W(fun (_,w) ->
        MP_TAC(PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL (rhs w))) THEN
    ANTS_TAC THENL
     [TATE_NODEFS(ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_RESTRICT]) THEN
      ASM_SMT_TAC[GROUP_SIGN_IN_CARRIER; GROUP_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[IN_NUMSEG; GROUP_SIGN_MUL; GROUP_SUM];
    ALL_TAC]) THEN
  (MAP_EVERY X_GEN_TAC [`c:A`; `x:(num->K)->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (group_cochains (G:K group) (M:B group#(A->B->B)) (SUC n)) (c:A) x IN
    group_carrier(FST(group_cochains G M (SUC n)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `SUC n`]
   MODULE_GROUP_COCHAINS) THEN
    ASM_SMT_TAC[MODULE_SMUL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) =
      `SND (group_cochains (G:K group) (M:B group#(A->B->B)) n)`
    then GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th] else NO_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
  ASM_CASES_TAC `(s:num->K) IN group_tuples G n` THENL
   [ALL_TAC;
    USE_THEN "bd" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION; SUC_SUB1]] THEN
  REWRITE_TAC[RESTRICTION; ASSUME `(s:num->K) IN group_tuples G n`] THEN
  USE_THEN "u" (fun th ->
    let sm = ASSUME `(s:num->K) IN group_tuples G n` in
    let ins t = MP (SPEC `s:num->K` (MATCH_MP th (ASSUME t))) sm in
    REWRITE_TAC[ins
                  `SND (group_cochains (G:K group) (M:B group#(A->B->B))
                          (SUC n)) (c:A) x IN
                     group_carrier(FST(group_cochains G M (SUC n)))`;
                ins `(x:(num->K)->B) IN
                     group_carrier(FST(group_cochains (G:K group)
                                         (M:B group#(A->B->B)) (SUC n)))`]) THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                                `FST(M:B group#(A->B->B))`;
                                 `SND(M:B group#(A->B->B)) (c:A)`; `0..SUC n`;
                                 rand(rand(rhs w))]
                                   GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [TATE_NODEFS(ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_RESTRICT; GROUP_HOMOMORPHISM_MODULE_SMUL]) THEN
    ASM_SMT_TAC[GROUP_SIGN_IN_CARRIER; GROUP_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG; o_THM] THEN DISCH_TAC THEN
  USE_THEN "Esmul" (fun th -> MP_TAC(SPECL
    [`x:(num->K)->B`; `c:A`; `s:num->K`; `i:num`] th)) THEN
  ANTS_TAC THENL [TATE_NODEFS(ASM_REWRITE_TAC[]); DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SIGN_SMUL THEN EXISTS_TAC `r:A ring` THEN
  TATE_NODEFS(ASM_REWRITE_TAC[]) THEN
  USE_THEN "E" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[GROUP_SUM]));;


(* ------------------------------------------------------------------------- *)
(* The norm splice and the differential in every degree.                     *)
(* ------------------------------------------------------------------------- *)

(* The norm map of 0-cochains is r-linear                                    *)
(* (MODULE_HOMOMORPHISM_GROUP_TATE_NORM), its coboundary is 0                *)
(* (GROUP_TATE_COBOUNDARY_NORM) and it kills the boundaries of 1-chains      *)
(* (GROUP_TATE_NORM_BOUNDARY). GROUP_TATE_DIFFERENTIAL: in every degree j    *)
(* the differential D j is an r-linear map X j -> X (j+1) and D (j+1) o D j  *)
(* = 0.                                                                      *)

let MODULE_HOMOMORPHISM_GROUP_TATE_NORM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G)
        ==> module_homomorphism r (group_cochains G M 0,group_cochains G M 0)
              (\f. RESTRICTION (group_tuples G 0)
                     (\t. group_module_norm G M act (f t)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
              MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `0`] GROUP_COCHAINS) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    GROUP_TUPLES_0; RESTRICTION_UNIV; GSYM CONJ_ASSOC] THEN
  (REWRITE_TAC[IN_ELIM_THM; IN_UNIV; LT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_homomorphism] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
           "module_homomorphism" with _ -> false)) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> if is_comb(concl th) &&
                  (try fst(dest_const(fst(strip_comb(concl th)))) =
                   "group_homomorphism" with _ -> false)
      then MP_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th)
        else NO_TAC) THEN
    ASM_SMT_TAC[IN; EXTENSIONAL_UNIV];
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL];
    ASM_SMT_TAC[]]));;

let GROUP_TATE_COBOUNDARY_NORM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ FINITE(group_carrier G) /\
        f IN group_carrier(FST(group_cochains G M 0))
        ==> group_coboundary G M act 0
             (RESTRICTION (group_tuples G 0)
               (\t. group_module_norm G M act (f t))) =
            group_id(FST(group_cochains G M 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `f:(num->K)->B`] GROUP_COCHAINS_0) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV] THEN
  SUBGOAL_THEN
   `group_module_norm G M act (x:B) IN
    group_invariants (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_NORM]; REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN
    STRIP_TAC] THEN
  ASM_SIMP_TAC[(PURE_REWRITE_RULE[module_on; group_div] GROUP_COBOUNDARY_0_CONST);
    ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`] GROUP_COCHAINS] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; IN_GROUP_TUPLES; GROUP_MUL_RINV]);;

let GROUP_TATE_NORM_BOUNDARY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (bd:num->((num->K)->B)->(num->K)->B) f.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!m (f:(num->K)->B).
           bd m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        f IN group_carrier(FST(group_cochains G M 1))
        ==> RESTRICTION (group_tuples G 0)
             (\t. group_module_norm G M act (bd 1 f t)) =
            group_id(FST(group_cochains G M 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV; NUMSEG_CLAUSES; ARITH; GROUP_SUM_CLAUSES_EXISTS; LT;
    ISPECL [`G:K group`; `M:B group#(A->B->B)`; `0`] GROUP_COCHAINS; FUN_EQ_THM] THEN
  X_GEN_TAC `t:num->K` THEN
  (MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`; `f:(num->K)->B`]
   IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `!g. (f:(num->K)->B) (\i. if i = 0 then g else t(i - 1)) = f (\l. g)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G ==> (f:(num->K)->B) (\l. g) IN
                group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `group_homomorphism (FST(M:B group#(A->B->B)),FST M)
                  (group_module_norm (G:K group) M (act:K->B->B))`
                    ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
      (\g. (act:K->B->B) (group_inv G g) ((f:(num->K)->B) (\l. g))) IN
      group_carrier(FST M) /\
    group_sum (FST M) (group_carrier G) (\g:K. f (\l. g)) IN
    group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV; GROUP_HOMOMORPHISM_MUL;
               GROUP_HOMOMORPHISM_INV]) THEN
  (SUBGOAL_THEN
   `group_module_norm G M act
     (group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
        (\g. (act:K->B->B) (group_inv G g) ((f:(num->K)->B) (\l. g)))) =
    group_module_norm G M act
      (group_sum (FST M) (group_carrier G) (\g:K. f (\l. g)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
    [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
     `group_module_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`;
     `group_carrier(G:K group)`;
     `\g. (act:K->B->B) (group_inv G g) ((f:(num->K)->B) (\l. g))`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
      `group_module_norm (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_carrier(G:K group)`; `\g:K. (f:(num->K)->B) (\l. g)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF; GROUP_INV] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; GROUP_INV];
    ALL_TAC]) THEN
  (MATCH_MP_TAC GROUP_MUL_RINV THEN
  SUBGOAL_THEN
   `group_module_norm G M act
     (group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
        (\g:K. (f:(num->K)->B) (\l. g))) IN
    group_invariants G M (act:K->B->B)`
  MP_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[group_invariants; IN_ELIM_THM]]));;

let GROUP_TATE_DIFFERENTIAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B)
    (bd:num->((num->K)->B)->(num->K)->B)
    (D:int->((num->K)->B)->(num->K)->B) deg.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!m (f:(num->K)->B).
           bd m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        (!j. deg j = if &0 <= j then num_of_int j else num_of_int(--j - &1)) /\
        (!j f. D j f =
               if &0 <= j then group_coboundary G M act (num_of_int j) f
               else if j = --(&1)
               then RESTRICTION (group_tuples G 0)
                      (\t. group_module_norm G M act (f t))
               else bd (num_of_int(--j - &1)) f)
        ==> !j. module_homomorphism r
                  (group_cochains G M (deg j),group_cochains G M (deg(j + &1)))
                  (D j) /\
                !x. x IN group_carrier(FST(group_cochains G M (deg j)))
                    ==> D (j + &1) (D j x) =
                        group_id(FST(group_cochains G M (deg(j + &1 + &1))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bd") (CONJUNCTS_THEN2 (LABEL_TAC "deg")
       (LABEL_TAC "D"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  X_GEN_TAC `j:int` THEN
  REPEAT_TCL DISJ_CASES_THEN
    (fun th -> try (X_CHOOSE_THEN `n:num` SUBST1_TAC th) with _ ->
       SUBST1_TAC th)
    (SPEC `j:int` GROUP_TATE_INT_CASES) THENL
   [(USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(D:int->((num->K)->B)->(num->K)->B) (&(SUC n)) =
                group_coboundary G (M:B group#(A->B->B)) (act:K->B->B) (SUC n)`
                  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  USE_THEN "D" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_POS; NUM_OF_INT_OF_NUM; GSYM ADD1;
              ADD_CLAUSES] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_COBOUNDARY] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COBOUNDARY_COBOUNDARY THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);
    (USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(D:int->((num->K)->B)->(num->K)->B) (&0) =
                group_coboundary G (M:B group#(A->B->B)) (act:K->B->B) 0`
                  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  USE_THEN "D" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_POS; NUM_OF_INT_OF_NUM; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[ONE; TWO; MODULE_HOMOMORPHISM_GROUP_COBOUNDARY] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COBOUNDARY_COBOUNDARY THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);
    (REWRITE_TAC[INT_ARITH `-- &1 + &1 + &1:int = &1`;
                 INT_ARITH `-- &1 + &1:int = &0`] THEN
  USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_ARITH `~(&0:int <= -- &1)`;
              INT_ARITH `--(-- &1) - &1:int = &0`;
              INT_POS; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN `(D:int->((num->K)->B)->(num->K)->B) (-- &1) =
                (\f. RESTRICTION (group_tuples (G:K group) 0)
                      (\t. group_module_norm G (M:B group#(A->B->B))
                             (act:K->B->B) (f t)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "D" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_TATE_NORM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_TATE_COBOUNDARY_NORM THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);
    (REWRITE_TAC[GROUP_TATE_INT_FACTS] THEN
  USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; GROUP_TATE_INT_FACTS] THEN
  SUBGOAL_THEN `(D:int->((num->K)->B)->(num->K)->B) (-- &(n + 2)) =
                bd (n + 1)` SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_GROUP_TATE_BOUNDARY; ADD_SUB];
    ALL_TAC]) THEN
    (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:num` SUBST1_TAC)
    (SPEC `n:num` num_CASES) THENL
   [ASM_SMT_TAC[GROUP_TATE_NORM_BOUNDARY];
    ASM_SMT_TAC[GROUP_TATE_INT_FACTS; NUM_OF_INT_OF_NUM; GROUP_TATE_BOUNDARY_BOUNDARY;
      ADD_SUB; SUC_SUB1]])]);;


(* ------------------------------------------------------------------------- *)
(* The bridges in degrees 0 and -1, and the module structure.                *)
(* ------------------------------------------------------------------------- *)

(* MODULE_GROUP_TATE_COHOMOLOGY: every Hhat^k is an r-module.                *)
(* GROUP_TATE_COHOMOLOGY_ZERO: Hhat^0 is isomorphic to                       *)
(* group_tate_cohomology_0 by evaluation of 0-cochains.                      *)
(* GROUP_TATE_COHOMOLOGY_MINUS_ONE: Hhat^-1 is isomorphic to                 *)
(* group_tate_cohomology_minus1; the image of the boundary of 1-chains is    *)
(* the augmentation span, since the boundary of the 1-chain supported at     *)
(* g^-1 with value x is g x - x. These three and                             *)
(* GROUP_TATE_COHOMOLOGY_POSITIVE are the bridges.                           *)

let MODULE_GROUP_TATE_COHOMOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) k.
        group_module r G M act /\ FINITE(group_carrier G)
        ==> module r (group_tate_cohomology G M act k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `(bd:K group->num->((num->K)->B)->(num->K)->B) G`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. if &0 <= j then num_of_int j else num_of_int(--j - &1)`]
   GROUP_TATE_DIFFERENTIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(BETA_RULE(SPEC `k - &1:int` th)) THEN
    MP_TAC(BETA_RULE(SPEC `k:int` th))) THEN
  REWRITE_TAC[INT_SUB_ADD; INT_ARITH `k - &1 + &1 + &1:int = k + &1`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF] THEN
  TATE_FOLD_TAC THEN
  ASM_SMT_TAC[MODULE_QUOTIENT_KERNEL_IMAGE; MODULE_GROUP_COCHAINS]);;

let GROUP_TATE_COHOMOLOGY_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G)
        ==> ?f. module_isomorphism r
                 (group_tate_cohomology G M act (&0),
                  group_tate_cohomology_0 G M act) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_tate_cohomology; group_tate_cohomology_0; module_on; LET_DEF; LET_END_DEF;
    INT_LE_REFL; INT_ARITH `&0 <= &0 + &1:int`; INT_ARITH `~(&0 <= &0 - &1:int)`;
    INT_ARITH `&0 - &1:int = -- &1`; INT_ARITH `--(-- &1) - &1:int = &0`;
    INT_ARITH `&0 + &1:int = &1`; NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC(REWRITE_RULE[module_on] MODULE_ISOMORPHISM_SUBQUOTIENTS) THEN
  EXISTS_TAC `\c:(num->K)->B. c ARB` THEN
  ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; MODULE_ISOMORPHISM_GROUP_COCHAINS_0] THEN
  REPEAT CONJ_TAC THENL
   [((MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN
  ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; ETA_AX]) THEN
               (ASM_SIMP_TAC[ONE; MODULE_HOMOMORPHISM_GROUP_COBOUNDARY]));
    (REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
  X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL MODULE_HOMOMORPHISM_GROUP_TATE_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[GROUP_TATE_COBOUNDARY_NORM]]);
    (MATCH_MP_TAC SUBMODULE_GROUP_IMAGE_GEN THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_NORM) THEN
  ASM_SIMP_TAC[]);
    (SUBGOAL_THEN
   `group_kernel
      (FST(group_cochains G (M:B group#(A->B->B)) 0),FST(group_cochains G M 1))
      (\f. group_coboundary (G:K group) M (act:K->B->B) 0 f) =
      group_cocycles G M act 0`
  SUBST1_TAC THENL [REWRITE_TAC[group_cocycles; ETA_AX; ONE]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_0 th]) THEN
  MESON_TAC[]);
    (REWRITE_TAC[group_image; EXTENSION; IN_IMAGE; GROUP_TUPLES_0;
                 RESTRICTION_UNIV] THEN
  X_GEN_TAC `y:B` THEN
  REWRITE_TAC[GROUP_COCHAINS_0; RIGHT_AND_EXISTS_THM] THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
  MESON_TAC[])]);;

let GROUP_TATE_COHOMOLOGY_MINUS_ONE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G)
        ==> ?f. module_isomorphism r
                 (group_tate_cohomology G M act (--(&1)),
                  group_tate_cohomology_minus1 G M act) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_tate_cohomology; group_tate_cohomology_minus1; module_on; LET_DEF; LET_END_DEF;
    INT_ARITH `-- &1 - &1:int = -- &2`; INT_ARITH `-- &1 + &1:int = &0`;
    INT_ARITH `~(&0:int <= -- &1)`; INT_ARITH `~(&0:int <= -- &2)`;
    INT_ARITH `~(-- &2:int = -- &1)`; INT_LE_REFL; INT_ARITH `--(-- &1) - &1:int = &0`;
    INT_ARITH `--(-- &2) - &1:int = &1`; NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC(REWRITE_RULE[module_on] MODULE_ISOMORPHISM_SUBQUOTIENTS) THEN
  EXISTS_TAC `\c:(num->K)->B. c ARB` THEN
  ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; MODULE_ISOMORPHISM_GROUP_COCHAINS_0;
    MODULE_GROUP_TATE_COHOMOLOGY_MINUS1] THEN
  MP_TAC(TATE_INSTANCE []
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
   MODULE_HOMOMORPHISM_GROUP_TATE_BOUNDARY) THEN
  REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MESON[SUB_REFL]
                `group_cochains (G:K group) (M:B group#(A->B->B)) (1 - 1) =
                              group_cochains G M 0`] THEN
  DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [(MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN
  ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; MODULE_HOMOMORPHISM_GROUP_TATE_NORM]);
    (REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
  X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) =
          "module_homomorphism" with _ -> false) &&
         can (find_term
                ((=) `group_cochains (G:K group) (M:B group#(A->B->B)) 1`))
                  (concl th)
      then MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)
        else NO_TAC) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    MP_TAC(BETA_RULE(TATE_INSTANCE []
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `c:(num->K)->B`] GROUP_TATE_NORM_BOUNDARY)) THEN
    ASM_REWRITE_TAC[]]);
    ((MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `0`]
     GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_UNIV; LT;
                  MESON[IN; EXTENSIONAL_UNIV]
                    `!f:(num->K)->B. f IN EXTENSIONAL (:num->K)`] THEN
  X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `ARB:num->K`) THEN REWRITE_TAC[];
    STRIP_TAC THEN EXISTS_TAC `\t:num->K. (y:B)` THEN ASM_REWRITE_TAC[]]) THEN
    (ASM_SMT_TAC[]));
    ((SUBGOAL_THEN
   `!f:(num->K)->B. f IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1)) ==> (\m
    (f:(num->K)->B). RESTRICTION (group_tuples (G:K group) (m - 1)) (\s.
    group_mul (FST(M:B group#(A->B->B))) (group_sum (FST M) (group_carrier G)
    (\g. (act:K->B->B) (group_inv G g)
    (f (\i. if i = 0 then g else s(i - 1))))) (group_mul (FST M) (group_sum
    (FST M) (1..m - 1) (\i. (if EVEN i then (\x. x) else group_inv (FST M))
    (group_sum (FST M) (group_carrier G) (\h. f (\l. if l < i - 1 then s l else
    if l = i - 1 then h else if l = i then group_mul G (group_inv G h)
    (s(i - 1)) else s(l - 1)))))) ((if EVEN m then (\x. x) else group_inv
    (FST M)) (group_sum (FST M) (group_carrier G)
    (\g. f (\l. if l < m - 1 then s l else g))))))) 1 f ARB = group_mul (FST M)
    (group_sum (FST M) (group_carrier G) (\g. (act:K->B->B) (group_inv G g)
    (f (\l. g)))) (group_inv (FST M) (group_sum (FST M) (group_carrier G)
    (\g. f (\l. g))))`
  (LABEL_TAC "ev1") THENL
   [X_GEN_TAC `f:(num->K)->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`; `f:(num->K)->B`]
     IN_GROUP_COCHAINS) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
    STRIP_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV; NUMSEG_CLAUSES; ARITH; LT;
                GROUP_SUM_CLAUSES_EXISTS] THEN
    SUBGOAL_THEN
      `!g. (f:(num->K)->B) (\i. if i = 0 then g else ARB(i - 1)) = f (\l. g)`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_MUL_LID; GROUP_INV; GROUP_SUM];
    ALL_TAC]) THEN
    (REWRITE_TAC[group_image; GSYM IMAGE_o; o_DEF] THEN
  W(fun (_,w) ->
    let s = rand(lhs w) in
    SUBGOAL_THEN
     (mk_eq(lhs w,
            mk_comb(mk_comb(
              `IMAGE:(((num->K)->B)->B)->(((num->K)->B)->bool)->B->bool`,
              `\x:(num->K)->B. group_mul (FST(M:B group#(A->B->B)))
                 (group_sum (FST M) (group_carrier G)
                   (\g. (act:K->B->B) (group_inv G g) (x (\l. g))))
                 (group_inv (FST M)
                    (group_sum (FST M) (group_carrier G)
                       (\g. x (\l. g))))`), s)))
     SUBST1_TAC) THENL
   [ASM_SMT_TAC[IMAGE_EQ];
    ALL_TAC]) THEN
    (ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter
     (REWRITE_RULE[group_div] o MATCH_MP GROUP_AUGMENTATION_SPAN_AS_MODULE_SPAN) ths)) THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:(num->K)->B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!g. g IN group_carrier G ==>
                      (c:(num->K)->B) (\l. g) IN
                      group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_TUPLES; IN_GROUP_COCHAINS];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    SUBGOAL_THEN
     `group_mul (FST(M:B group#(A->B->B))) (group_sum (FST M) (group_carrier G)
      (\g. (act:K->B->B) (group_inv G g) ((c:(num->K)->B) (\l. g)))) (group_inv
      (FST M) (group_sum (FST M) (group_carrier G) (\g. c (\l. g)))) =
      group_sum (FST M) (group_carrier G) (\g. group_mul (FST M)
      (act (group_inv G g) (c (\l. g))) (group_inv (FST M) (c (\l. g))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_SUM_MUL; FINITE_RESTRICT; GROUP_INV;
                   GSYM ABELIAN_GROUP_SUM_INV];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_SUBGROUP_SUM; SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN; MODULE_SPAN_INC_GEN;
      GROUP_INV];
    ALL_TAC]) THEN
    (MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (\x:(num->K)->B. group_mul (FST(M:B group#(A->B->B))) (group_sum
      (FST M) (group_carrier G) (\g. (act:K->B->B) (group_inv G g)
      (x (\l. g)))) (group_inv (FST M) (group_sum (FST M) (group_carrier G)
      (\g. x (\l. g))))) (group_carrier(FST(group_cochains G M 1))) =
      group_image (FST(group_cochains G M 1),FST M) ((\c:(num->K)->B. c ARB) o
      ((\m (f:(num->K)->B). RESTRICTION (group_tuples (G:K group) (m - 1)) (\s.
      group_mul (FST(M:B group#(A->B->B))) (group_sum (FST M) (group_carrier G)
      (\g. (act:K->B->B) (group_inv G g)
      (f (\i. if i = 0 then g else s(i - 1))))) (group_mul (FST M) (group_sum
      (FST M) (1..m - 1) (\i. (if EVEN i then (\x. x) else group_inv (FST M))
      (group_sum (FST M) (group_carrier G) (\h. f (\l. if l < i - 1 then s l
      else if l = i - 1 then h else if l = i then group_mul G (group_inv G h)
      (s(i - 1)) else s(l - 1)))))) ((if EVEN m then (\x. x) else group_inv
      (FST M)) (group_sum (FST M) (group_carrier G)
      (\g. f (\l. if l < m - 1 then s l else g))))))) 1))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[group_image; IMAGE_EQ; o_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUBMODULE_GROUP_IMAGE_GEN; MODULE_GROUP_COCHAINS; MODULE_HOMOMORPHISM_COMPOSE;
      MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; MODULE_ISOMORPHISM_GROUP_COCHAINS_0];
    ALL_TAC]) THEN
    (REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
     X_GEN_TAC `y:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:K` (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `RESTRICTION (group_tuples (G:K group) 1)
                (\t. if t 0 = group_inv G g then (x:B) else group_id
                       (FST(M:B group#(A->B->B))))` THEN
  SUBGOAL_THEN
   `!z:B. z IN group_carrier(FST(M:B group#(A->B->B)))
          ==> group_sum (FST M) (group_carrier G)
                (\h. if h = group_inv G (g:K) then z else group_id (FST M)) = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B))) {group_inv G (g:K)}
        (\h. if h = group_inv G g then (z:B) else group_id (FST M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      ASM_SIMP_TAC[SING_SUBSET; IN_SING; GROUP_INV];
      ASM_REWRITE_TAC[GROUP_SUM_SING]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`;
      FORALL_UNWIND_THM2] THEN
    (AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
      (\h. if h = group_inv G (g:K) then (act:K->B->B) g x else
             group_id (FST M))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM_EQ; GROUP_INV_INV; GROUP_INV];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);
    (ASM_SIMP_TAC[IN_GROUP_COCHAINS; RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`;
              FORALL_UNWIND_THM2] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) THENL
     [(COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID]);
      (ASM_SMT_TAC[])]]))]);;

(* ------------------------------------------------------------------------- *)
(* Induced maps, the connecting map, restriction and corestriction.          *)
(* ------------------------------------------------------------------------- *)

(* group_tate_cohomology_map G N act' k u x: the class in Hhat^k(G,N) of the *)
(* image under u of a representative of x. group_tate_connecting_map G       *)
(* (M1,M2) (act1,act2) (u,v) k x: the class in Hhat^(k+1)(G,M1) of a lift a  *)
(* with u o a = d b for a lift b of a representative of x (d the Tate        *)
(* differential of M2 in degree k). group_tate_cohomology_restriction G h M  *)
(* act k x: for k >= 0 the class of the restricted cochain; for k = -m-1 the *)
(* class of the transfer, the sum over (m+1)-tuples of left cosets X_0..X_m  *)
(* of r(X_0)^-1 f(r(X_i) w_i r(X_(i+1))^-1) with r(X) = @g. g IN X.          *)
(* group_tate_cohomology_corestriction G h M act k x: for k = n >= 0 the     *)
(* class of the cochain t |-> sum over X of r((t_0..t_(n-1)) X) c(i |->      *)
(* group_transfer_element G (t i) ((t_(i+1)..t_(n-1)) X)), Algebra's         *)
(* group_corestriction_cochain_1 for n = 1 and group_module_relative_norm    *)
(* for n = 0; for k < 0 the class of the chain extended by zero from tuples  *)
(* in h.                                                                     *)

let group_tate_cohomology_map = new_definition
 `group_tate_cohomology_map (G:K group) (N:C group#(A->C->C))
                            (act':K->C->C) (k:int) (u:B->C)
                            (x:((num->K)->B)->bool) =
        @y. y IN group_carrier(FST(group_tate_cohomology G N act' k)) /\
            group_cochain_map G
             (if &0 <= k then num_of_int k else num_of_int(--k - &1)) u
             (@c. c IN x) IN y`;;

let group_tate_connecting_map = new_definition
 `group_tate_connecting_map (G:K group)
    (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1:K->B->B,act2:K->C->C)
    (u:B->C,v:C->D) (k:int) (x:((num->K)->D)->bool) =
  let n = if &0 <= k then num_of_int k else num_of_int(--k - &1) in
  let n' = if &0 <= k + &1 then num_of_int(k + &1)
           else num_of_int(--(k + &1) - &1) in
  let d = \f:(num->K)->C.
    if &0 <= k then group_coboundary G M2 act2 (num_of_int k) f
    else if k = --(&1)
    then RESTRICTION (group_tuples G 0)
          (\t. group_module_norm G M2 act2 (f t))
    else let m = num_of_int(--k - &1) in
         RESTRICTION (group_tuples G (m - 1))
          (\s. group_mul (FST M2)
                (group_sum (FST M2) (group_carrier G)
                  (\g. act2 (group_inv G g)
                            (f (\i. if i = 0 then g else s(i - 1)))))
                (group_mul (FST M2)
                  (group_sum (FST M2) (1..m - 1)
                    (\i. (if EVEN i then (\w. w) else group_inv (FST M2))
                         (group_sum (FST M2) (group_carrier G)
                           (\h. f (\l. if l < i - 1 then s l
                                       else if l = i - 1 then h
                                       else if l = i
                                       then group_mul G (group_inv G h)
                                                      (s(i - 1))
                                       else s(l - 1))))))
                  ((if EVEN m then (\w. w) else group_inv (FST M2))
                   (group_sum (FST M2) (group_carrier G)
                     (\g. f (\l. if l < m - 1 then s l else g)))))) in
  @y. y IN group_carrier(FST(group_tate_cohomology G M1 act1 (k + &1))) /\
      ?a b. a IN y /\ b IN group_carrier(FST(group_cochains G M2 n)) /\
            group_cochain_map G n v b = (@z. z IN x) /\
            group_cochain_map G n' u a = d b`;;

let group_tate_cohomology_restriction = new_definition
 `group_tate_cohomology_restriction (G:K group) (h:K->bool)
    (M:B group#(A->B->B)) (act:K->B->B) (k:int) (x:((num->K)->B)->bool) =
  @y. y IN group_carrier(FST(group_tate_cohomology (subgroup_generated G h)
                                                   M act k)) /\
      (if &0 <= k
       then RESTRICTION (group_tuples (subgroup_generated G h) (num_of_int k))
                        (@c. c IN x)
       else let m = num_of_int(--k - &1) in
            RESTRICTION (group_tuples (subgroup_generated G h) m)
             (\w. group_sum (FST M)
                   {X | (!i. i <= m
                             ==> X i IN {left_coset G g h |g|
                                         g IN group_carrier G}) /\
                        (!i. m < i ==> X i = {})}
                   (\X. act (group_inv G (@g. g IN X 0))
                            ((@c. c IN x)
                             (\i. group_mul G (@g. g IN X i)
                                   (group_mul G (w i)
                                     (group_inv G (@g. g IN X(SUC i)))))))))
      IN y`;;

let group_tate_cohomology_corestriction = new_definition
 `group_tate_cohomology_corestriction (G:K group) (h:K->bool)
    (M:B group#(A->B->B)) (act:K->B->B) (k:int) (x:((num->K)->B)->bool) =
  @y. y IN group_carrier(FST(group_tate_cohomology G M act k)) /\
      (if &0 <= k
       then let n = num_of_int k in
            RESTRICTION (group_tuples G n)
             (\t. group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                   (\X. act (@g. g IN left_coset G
                                         (group_tuple_product G n t) X)
                            ((@c. c IN x)
                             (\i. group_transfer_element G (t i)
                                   (left_coset G
                                     (group_tuple_product G (n - SUC i)
                                       (\j. t(SUC i + j))) X)))))
       else let m = num_of_int(--k - &1) in
            RESTRICTION (group_tuples G m)
             (\t. if t IN group_tuples (subgroup_generated G h) m
                  then (@c. c IN x) t else group_id(FST M)))
      IN y`;;


(* ------------------------------------------------------------------------- *)
(* Classes in subquotients.                                                  *)
(* ------------------------------------------------------------------------- *)

(* For submodules s SUBSET k of X, the class @y. y IN carrier /\ c IN y of   *)
(* an element c of k is its coset (SUBQUOTIENT_CLASS); a module map carrying *)
(* (k1,s1) into (k2,s2) induces a module map of the subquotients in this     *)
(* select form, and it sends a representative's image into the image class   *)
(* (MODULE_HOMOMORPHISM_SUBQUOTIENTS).                                       *)

let SUBQUOTIENT_CLASS = prove
 (`!r (X:B group#(A->B->B)) k s.
        module r X /\ submodule r X k /\ submodule r X s /\ s SUBSET k
        ==> s normal_subgroup_of subgroup_generated (FST X) k /\
            group_carrier(subgroup_generated (FST X) k) = k /\
            (!c. c IN k
                 ==> (@y. y IN group_carrier(FST(quotient_module
                                (subgroup_generated (FST X) k,SND X) s)) /\
                          c IN y) =
                     right_coset (subgroup_generated (FST X) k) s c) /\
            (!y c. y IN group_carrier(FST(quotient_module
                          (subgroup_generated (FST X) k,SND X) s)) /\ c IN y
                   ==> c IN k /\
                       y = right_coset (subgroup_generated (FST X) k) s c) /\
            (!y. y IN group_carrier(FST(quotient_module
                        (subgroup_generated (FST X) k,SND X) s))
                 ==> (@c. c IN y) IN y)`,
  (REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `k:B->bool`;
                       `s:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k subgroup_of (G:B group) /\ s subgroup_of G` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:B group) k) = k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) normal_subgroup_of subgroup_generated G k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_SUBGROUP_GENERATED; MODULE_IMP_ABELIAN_GROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
     SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[quotient_module]) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[QUOTIENT_GROUP_SELECT_CLASS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `y IN group_carrier(quotient_group
                   (subgroup_generated (G:B group) k) s)` THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; group_cosets; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(c:B) IN k` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:B) IN right_coset (subgroup_generated G k) s z` THEN
      REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      ASM_SMT_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`subgroup_generated (G:B group) k`; `s:B->bool`;
                   `z:B`; `c:B`] RIGHT_COSETS_EQ) THEN
    ASM_SMT_TAC[DISJOINT; IN_RIGHT_COSET_SELF; normal_subgroup_of];
    ASM_SMT_TAC[QUOTIENT_GROUP_REPRESENTATIVE]]));;

let MODULE_HOMOMORPHISM_SUBQUOTIENTS = prove
 (`!r (X:C group#(A->C->C)) (Y:B group#(A->B->B)) f k1 s1 k2 s2.
        module r X /\ module r Y /\ module_homomorphism r (X,Y) f /\
        submodule r X k1 /\ submodule r X s1 /\ s1 SUBSET k1 /\
        submodule r Y k2 /\ submodule r Y s2 /\ s2 SUBSET k2 /\
        IMAGE f k1 SUBSET k2 /\ IMAGE f s1 SUBSET s2
        ==> module_homomorphism r
             (quotient_module (subgroup_generated (FST X) k1,SND X) s1,
              quotient_module (subgroup_generated (FST Y) k2,SND Y) s2)
             (\x. @y. y IN group_carrier(FST(quotient_module
                             (subgroup_generated (FST Y) k2,SND Y) s2)) /\
                      f(@c. c IN x) IN y) /\
            !x c. x IN group_carrier(FST(quotient_module
                          (subgroup_generated (FST X) k1,SND X) s1)) /\
                  c IN x
                  ==> f c IN (@y. y IN group_carrier(FST(quotient_module
                                   (subgroup_generated (FST Y) k2,SND Y) s2)) /\
                                  f(@c. c IN x) IN y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:C group`; `e:A->C->C`; `H:B group`;
                       `e':A->B->B`; `f:C->B`; `k1:C->bool`; `s1:C->bool`;
                       `k2:B->bool`; `s2:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:C group,(e:A->C->C))`; `k1:C->bool`;
                 `s1:C->bool`] SUBQUOTIENT_CLASS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:B group,(e':A->B->B))`; `k2:B->bool`;
                 `s2:B->bool`] SUBQUOTIENT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "Y1") (CONJUNCTS_THEN2 (LABEL_TAC "Y2")
      (LABEL_TAC "Y3"))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "X1") (CONJUNCTS_THEN2 (LABEL_TAC "X2")
      (LABEL_TAC "X3"))))) THEN
  ABBREV_TAC `ps = \x. right_coset (subgroup_generated (H:B group) k2) s2
                         ((f:C->B) x)` THEN
  (SUBGOAL_THEN `module r (subgroup_generated G k1,(e:A->C->C)) /\
                module r (subgroup_generated H k2,(e':A->B->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (subgroup_generated H k2,(e':A->B->B)) s2 /\
                submodule r (subgroup_generated G k1,(e:A->C->C)) s1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r ((subgroup_generated G k1,(e:A->C->C)),
                           quotient_module
                             (subgroup_generated H k2,(e':A->B->B)) s2)
                        (ps:C->B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    SUBGOAL_THEN
      `(\x. right_coset (subgroup_generated (H:B group) k2) s2 ((f:C->B) x)) =
                  right_coset (subgroup_generated H k2) s2 o f`
                    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(subgroup_generated (H:B group) k2,(e':A->B->B))` THEN
    ASM_SMT_TAC[module_on; MODULE_HOMOMORPHISM_INTO_SUBMODULE; SND;
      MODULE_HOMOMORPHISM_FROM_SUBMODULE; MODULE_EPIMORPHISM_RIGHT_COSET;
      MODULE_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:C group) k1`;
                 `e:A->C->C`; `s1:C->bool`;
                 `FST(quotient_module (subgroup_generated (H:B group) k2,
                                       (e':A->B->B)) s2)`;
                 `SND(quotient_module (subgroup_generated (H:B group) k2,
                                       (e':A->B->B)) s2)`;
                 `ps:C->B->bool`] QUOTIENT_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:C) IN k1 /\ (f:C->B) c IN s2 /\ (f:C->B) c IN k2`
    STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[quotient_module; QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP;
      normal_subgroup_of];
    ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `g:(C->bool)->B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gform"))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(quotient_module (subgroup_generated (G:C group)
    k1,(e:A->C->C)) s1)) ==> !c. c IN x ==> (@y. y IN
    group_carrier(FST(quotient_module (subgroup_generated (H:B group) k2,
    (e':A->B->B)) s2)) /\ (f:C->B)(@c. c IN x) IN y) = g x /\ g x = right_coset
    (subgroup_generated H k2) s2 (f c)`
  (LABEL_TAC "FG") THENL
   [X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN X_GEN_TAC `c:C` THEN
    DISCH_TAC THEN
    USE_THEN "X3" (MP_TAC o SPEC `x:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(f:C->B)(@c. c IN x) IN k2 /\ (f:C->B) c IN k2`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_EQ; MODULE_QUOTIENT_MODULE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "FG" (MP_TAC o SPEC `x:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:C`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    CONJ_TAC THENL [ASM_SMT_TAC[normal_subgroup_of]; ALL_TAC] THEN
    USE_THEN "X2" (MP_TAC o SPECL [`x:C->bool`; `c:C`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[]]));;

let MODULE_EXACTNESS_SUBST = prove
 (`!r (A:B group#(Z->B->B)) (B':C group#(Z->C->C)) (C':D group#(Z->D->D))
    (f:B->C) (g:C->D) f' g'.
        f = f' /\ g = g' /\ module_exactness r (A,B',C') (f,g)
        ==> module_exactness r (A,B',C') (f',g')`,
  ASM_SMT_TAC[]);;

let GROUP_SUM_MODULE_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u k (g:I->B).
        module r M /\ module r N /\ module_homomorphism r (M,N) u /\
        FINITE k /\ (!i. i IN k ==> g i IN group_carrier(FST M))
        ==> u(group_sum (FST M) k g) = group_sum (FST N) k (\i. u(g i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`; `u:B->C`;
    `k:I->bool`; `g:I->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
    o_DEF]);;


(* ------------------------------------------------------------------------- *)
(* Cohomology of int-indexed complexes of modules.                           *)
(* ------------------------------------------------------------------------- *)

(* A complex is a family X j of r-modules with r-linear d j : X j -> X (j+1) *)
(* and d (j+1) o d j = 0; its cohomology in degree k is the kernel of d k    *)
(* modulo the image of d (k-1), the shape of group_tate_cohomology. A chain  *)
(* map induces module maps of the cohomologies, in the select form           *)
(* (MODULE_COMPLEX_COHOMOLOGY_MAP).                                          *)

let MODULE_COMPLEX_KERNEL_IMAGE = prove
 (`!r (X:int->B group#(A->B->B)) d k.
        (!j. module r (X j)) /\
        (!j. module_homomorphism r (X j,X(j + &1)) (d j)) /\
        (!j x. x IN group_carrier(FST(X j))
               ==> d (j + &1) (d j x) = group_id(FST(X(j + &1 + &1))))
        ==> submodule r (X k)
              (group_kernel (FST(X k),FST(X(k + &1))) (d k)) /\
            submodule r (X k)
              (group_image (FST(X(k - &1)),FST(X k)) (d(k - &1))) /\
            group_image (FST(X(k - &1)),FST(X k)) (d(k - &1)) SUBSET
            group_kernel (FST(X k),FST(X(k + &1))) (d k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module_homomorphism r
                 ((X:int->B group#(A->B->B))(k - &1),X k) (d(k - &1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBMODULE_GROUP_IMAGE_GEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; group_image; group_kernel; IN_ELIM_THM;
                IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k - &1:int`; `w:B`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_INTER]; ALL_TAC] THEN
    REWRITE_TAC[INT_SUB_ADD; INT_ARITH `k - &1 + &1 + &1:int = k + &1`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]]);;

(* Every class of the cohomology of a complex contains its select            *)
(* representative, its elements are cocycles, and classes that share an      *)
(* element are equal.                                                        *)

let MODULE_COMPLEX_CLASS = prove
 (`!r (X:int->B group#(A->B->B)) d H k.
        (!j. module r (X j)) /\
        (!j. module_homomorphism r (X j,X(j + &1)) (d j)) /\
        (!j x. x IN group_carrier(FST(X j))
               ==> d (j + &1) (d j x) = group_id(FST(X(j + &1 + &1)))) /\
        (!j. H j =
             quotient_module
              (subgroup_generated (FST(X j))
                 (group_kernel (FST(X j),FST(X(j + &1))) (d j)),SND(X j))
              (group_image (FST(X(j - &1)),FST(X j)) (d(j - &1))))
        ==> (!x. x IN group_carrier(FST(H k)) ==> (@c. c IN x) IN x) /\
            (!x c. x IN group_carrier(FST(H k)) /\ c IN x
                   ==> c IN group_carrier(FST(X k)) /\
                       d k c = group_id(FST(X(k + &1)))) /\
            (!x y c. x IN group_carrier(FST(H k)) /\
                     y IN group_carrier(FST(H k)) /\ c IN x /\ c IN y
                     ==> x = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H")))) THEN
  MP_TAC(SPEC_ALL MODULE_COMPLEX_KERNEL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(X:int->B group#(A->B->B)) k`;
    `group_kernel (FST((X:int->B group#(A->B->B)) k),FST(X(k + &1))) (d k)`;
    `group_image (FST((X:int->B group#(A->B->B))(k - &1)),FST(X k))
       (d(k - &1))`] SUBQUOTIENT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "cos") (LABEL_TAC "sel"))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sel" ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP (ASSUME
      `!y c. y IN group_carrier(FST(quotient_module (subgroup_generated
       (FST((X:int->B group#(A->B->B)) k)) (group_kernel
       (FST(X k),FST(X(k + &1))) (d k)),SND(X k)) (group_image
       (FST(X(k - &1)),FST(X k)) (d(k - &1))))) /\ c IN y ==> c IN group_kernel
       (FST(X k),FST(X(k + &1))) (d k) /\ y = right_coset (subgroup_generated
       (FST(X k)) (group_kernel (FST(X k),FST(X(k + &1))) (d k))) (group_image
       (FST(X(k - &1)),FST(X k)) (d(k - &1))) c`)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM];
    ASM_SMT_TAC[]]);;

let MODULE_COMPLEX_COHOMOLOGY_MAP = prove
 (`!r (X:int->B group#(A->B->B)) d HX (Y:int->C group#(A->C->C)) e HY u k.
        (!j. module r (X j)) /\
        (!j. module_homomorphism r (X j,X(j + &1)) (d j)) /\
        (!j x. x IN group_carrier(FST(X j))
               ==> d (j + &1) (d j x) = group_id(FST(X(j + &1 + &1)))) /\
        (!j. HX j =
             quotient_module
              (subgroup_generated (FST(X j))
                 (group_kernel (FST(X j),FST(X(j + &1))) (d j)),SND(X j))
              (group_image (FST(X(j - &1)),FST(X j)) (d(j - &1)))) /\
        (!j. module r (Y j)) /\
        (!j. module_homomorphism r (Y j,Y(j + &1)) (e j)) /\
        (!j x. x IN group_carrier(FST(Y j))
               ==> e (j + &1) (e j x) = group_id(FST(Y(j + &1 + &1)))) /\
        (!j. HY j =
             quotient_module
              (subgroup_generated (FST(Y j))
                 (group_kernel (FST(Y j),FST(Y(j + &1))) (e j)),SND(Y j))
              (group_image (FST(Y(j - &1)),FST(Y j)) (e(j - &1)))) /\
        (!j. module_homomorphism r (X j,Y j) (u j)) /\
        (!j x. x IN group_carrier(FST(X j))
               ==> u (j + &1) (d j x) = e j (u j x))
        ==> module_homomorphism r (HX k,HY k)
             (\x. @y. y IN group_carrier(FST(HY k)) /\ u k (@c. c IN x) IN y) /\
            !x c. x IN group_carrier(FST(HX k)) /\ c IN x
                  ==> u k c IN
                      (@y. y IN group_carrier(FST(HY k)) /\
                           u k (@c. c IN x) IN y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL MODULE_COMPLEX_KERNEL_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `Y:int->C group#(A->C->C)`; `e:int->C->C`;
                 `k:int`] MODULE_COMPLEX_KERNEL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_SUBQUOTIENTS THEN
  ASM_REWRITE_TAC[] THEN
  (ASM_REWRITE_TAC[ETA_AX; SUBSET; FORALL_IN_IMAGE; group_kernel; group_image; IN_ELIM_THM;
     IN_IMAGE] THEN
  SUBGOAL_THEN `group_homomorphism (FST((X:int->B group#(A->B->B)) k),
                                    FST((Y:int->C group#(A->C->C)) k)) (u k) /\
                group_homomorphism (FST((X:int->B group#(A->B->B))(k + &1)),
                                    FST((Y:int->C group#(A->C->C))(k + &1)))
                                   (u(k + &1)) /\
                group_homomorphism (FST((X:int->B group#(A->B->B))(k - &1)),
                                    FST((Y:int->C group#(A->C->C))(k - &1)))
                                   (u(k - &1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  CONJ_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THENL
   [ASM_SMT_TAC[];
    EXISTS_TAC `(u:int->B->C)(k - &1) x'` THEN
    ASM_SMT_TAC[]]));;

(* The two maps of a short exact sequence of complexes are homomorphisms.    *)

let MODULE_COMPLEX_SES_HOMOMORPHISMS = prove
 (`!r (X1:int->B group#(A->B->B)) (X2:int->C group#(A->C->C))
     (X3:int->D group#(A->D->D)) u v.
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j))
        ==> (!j. module_homomorphism r (X1 j,X2 j) (u j)) /\
            (!j. module_homomorphism r (X2 j,X3 j) (v j))`,
  ASM_SIMP_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE; MODULE_EPIMORPHISM]);;

let MODULE_COMPLEX_CONNECTING_LIFT = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v k z.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        z IN group_kernel (FST(X3 k),FST(X3(k + &1))) (d3 k)
        ==> ?a b. a IN group_carrier(FST(X1(k + &1))) /\
                  b IN group_carrier(FST(X2 k)) /\
                  v k b = z /\ u (k + &1) a = d2 k b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:int` o check (fun th -> is_forall(concl th) &&
    can (find_term
           (fun t -> try fst(dest_const t) = "short_exact_module_sequence" with
              Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_EPIMORPHISM;
              group_image] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `z:D`) THEN REWRITE_TAC[IN_IMAGE] THEN
  (MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `z IN group_kernel (FST((X3:int->D group#(A->D->D)) k),
                                    FST(X3(k + &1))) (d3 k)` THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `b:C`
                 (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))] THEN
  FIRST_ASSUM(MP_TAC o SPEC `k + &1:int` o
              check (fun th -> is_forall(concl th) &&
    can (find_term
           (fun t -> try fst(dest_const t) = "short_exact_module_sequence" with
              Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT1 o CONJUNCT2) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `(d2:int->C->C) k b`) THEN
  REWRITE_TAC[group_image; group_kernel; IN_ELIM_THM; IN_IMAGE]) THEN
  (MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `k:int` o
                    check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `d2:int->C->C`)) (concl th))) THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `v:int->C->D`)) (concl th) &&
        can (find_term ((=) `d2:int->C->C`)) (concl th)
        then MP_TAC(SPECL [`k:int`; `b:C`] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `z IN group_kernel (FST((X3:int->D group#(A->D->D)) k),
                                      FST(X3(k + &1))) (d3 k)` THEN
      SIMP_TAC[group_kernel; IN_ELIM_THM]];
    ASM_SMT_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The select forms of the maps on the cohomology of a cochain complex       *)
(* (Algebra/cochain_complexes.ml). The class in the cohomology that contains *)
(* a given cocycle is the class of that cocycle; so the maps written with    *)
(* the choice operator agree, on the cohomology, with cochain_cohomology_map *)
(* and cochain_connecting_map.                                               *)
(* ------------------------------------------------------------------------- *)

let COCHAIN_COHOMOLOGY_CLASS_SELECT = prove
 (`!r (C:num->X group#(A->X->X)) d n.
        cochain_complex r (C,d)
        ==> (!c. c IN cochain_cocycles (C,d) n
                 ==> (@y. y IN group_carrier
                                   (FST(cochain_cohomology (C,d) n)) /\
                          c IN y) =
                     cochain_cohomology_class (C,d) n c) /\
            (!y c. y IN group_carrier(FST(cochain_cohomology (C,d) n)) /\
                   c IN y
                   ==> c IN cochain_cocycles (C,d) n /\
                       y = cochain_cohomology_class (C,d) n c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(C:num->X group#(A->X->X)) n`;
    `cochain_cocycles (C:num->X group#(A->X->X),d:num->X->X) n`;
    `cochain_coboundaries (C:num->X group#(A->X->X),d:num->X->X) n`]
   SUBQUOTIENT_CLASS) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_PAIR; module_on;
              COCHAIN_COHOMOLOGY_CLASS_ALT] THEN
  ASM_SMT_TAC[SUBMODULE_COCHAIN_COCYCLES; SUBMODULE_COCHAIN_COBOUNDARIES;
    COCHAIN_COBOUNDARIES_SUBSET_COCYCLES; COCHAIN_COMPLEX_IMP_MODULE]);;

let COCHAIN_COHOMOLOGY_MAP_SELECT = prove
 (`!r (K:(num->X group#(A->X->X))#(num->X->X))
     (K':(num->Y group#(A->Y->Y))#(num->Y->Y)) f n x.
        cochain_complex r K /\ cochain_complex r K' /\
        cochain_homomorphism r (K,K') f /\
        x IN group_carrier(FST(cochain_cohomology K n))
        ==> (@y. y IN group_carrier(FST(cochain_cohomology K' n)) /\
                 f n (@c. c IN x) IN y) =
            cochain_cohomology_map K' n f x`,
  REWRITE_TAC[FORALL_PAIR_THM; cochain_cohomology_map] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o SPEC `n:num` o
    MATCH_MP COCHAIN_COHOMOLOGY_CLASS_SELECT) THEN
  MATCH_MP_TAC COCHAIN_HOMOMORPHISM_COCYCLES THEN
  ASM_MESON_TAC[COCHAIN_COHOMOLOGY_REPRESENTATIVE]);;

let COCHAIN_CONNECTING_MAP_SELECT = prove
 (`!r (C1:num->X group#(A->X->X)) d1 (C2:num->Y group#(A->Y->Y)) d2
     (C3:num->Z group#(A->Z->Z)) d3 u v n x.
        short_exact_cochain_sequence r ((C1,d1),(C2,d2),(C3,d3)) (u,v) /\
        x IN group_carrier(FST(cochain_cohomology (C3,d3) n))
        ==> (@y. y IN group_carrier(FST(cochain_cohomology (C1,d1) (SUC n))) /\
                 ?a b. a IN y /\ b IN group_carrier(FST(C2 n)) /\
                       v n b = (@z. z IN x) /\ u (SUC n) a = d2 n b) =
            cochain_connecting_map ((C1,d1),(C2,d2)) (u,v) n x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(C3:num->Z group#(A->Z->Z),d3:num->Z->Z)`; `n:num`;
    `x:Z->bool`] COCHAIN_COHOMOLOGY_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `z = @z:Z. z IN x` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHORT_EXACT_COCHAIN_SEQUENCE_LIFT) THEN
  ASM_REWRITE_TAC[IN_COCHAIN_COCYCLES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:X` (X_CHOOSE_THEN `b0:Y`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
    `C2:num->Y group#(A->Y->Y)`; `d2:num->Y->Y`;
    `C3:num->Z group#(A->Z->Z)`; `d3:num->Z->Z`; `u:num->X->Y`;
    `v:num->Y->Z`; `n:num`; `z:Z`] COCHAIN_CONNECTING_MAP_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "conn") THEN
  MP_TAC(ISPECL [`r:A ring`; `C1:num->X group#(A->X->X)`; `d1:num->X->X`;
                 `SUC n`] COCHAIN_COHOMOLOGY_CLASS_SELECT) THEN
  ASM_REWRITE_TAC[IN_COCHAIN_COCYCLES] THEN
  DISCH_THEN(LABEL_TAC "cls" o CONJUNCT2) THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:X->bool` THEN
  REWRITE_TAC[] THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "conn" (MP_TAC o SPECL [`a0:X`; `b0:Y`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `(C1:num->X group#(A->X->X),d1:num->X->X)`; `SUC n`]
       CARRIER_COCHAIN_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[IN_COCHAIN_COCYCLES];
      ASM_SMT_TAC[COCHAIN_COHOMOLOGY_CLASS_PAIR; IN_RIGHT_COSET_SELF; SUBMODULE_IMP_SUBGROUP;
        SUBMODULE_COCHAIN_COBOUNDARIES]]]);;

(* ------------------------------------------------------------------------- *)
(* A complex indexed by the integers, read from the degree k - 1 on, is a    *)
(* cochain complex in the sense of Algebra/cochain_complexes.ml (f n is the  *)
(* degree k - 1 + n). MODULE_COMPLEX_COCHAIN_SEQUENCE states this for a      *)
(* short exact sequence of such complexes: the cohomology in the degrees k   *)
(* and k + 1 is the cohomology of the cochain complexes in the degrees n and *)
(* n + 1, and the maps induced by u and v and the connecting map agree with  *)
(* the maps of the cochain complexes. The lemmas on complexes below are the  *)
(* theorems of Algebra/cochain_complexes.ml carried over by it.              *)
(* ------------------------------------------------------------------------- *)

let MODULE_COMPLEX_INDEX_SHIFT = prove
 (`!k:int. ?f:num->int. (!n. f(SUC n) = f n + &1) /\ f 0 + &1 = k`,
  GEN_TAC THEN EXISTS_TAC `\n:num. (k:int) - &1 + &n` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let MODULE_COMPLEX_COCHAIN_SEQUENCE = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v H1 H2 H3 k.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        (!j. H1 j =
             quotient_module
              (subgroup_generated (FST(X1 j))
                 (group_kernel (FST(X1 j),FST(X1(j + &1))) (d1 j)),SND(X1 j))
              (group_image (FST(X1(j - &1)),FST(X1 j)) (d1(j - &1)))) /\
        (!j. H2 j =
             quotient_module
              (subgroup_generated (FST(X2 j))
                 (group_kernel (FST(X2 j),FST(X2(j + &1))) (d2 j)),SND(X2 j))
              (group_image (FST(X2(j - &1)),FST(X2 j)) (d2(j - &1)))) /\
        (!j. H3 j =
             quotient_module
              (subgroup_generated (FST(X3 j))
                 (group_kernel (FST(X3 j),FST(X3(j + &1))) (d3 j)),SND(X3 j))
              (group_image (FST(X3(j - &1)),FST(X3 j)) (d3(j - &1))))
        ==> ?C1 e1 C2 e2 C3 e3 cu cv n.
              short_exact_cochain_sequence r
                ((C1,e1),(C2,e2),(C3,e3)) (cu,cv) /\
              cochain_cohomology (C1,e1) n = H1 k /\
              cochain_cohomology (C2,e2) n = H2 k /\
              cochain_cohomology (C3,e3) n = H3 k /\
              cochain_cohomology (C1,e1) (SUC n) = H1(k + &1) /\
              cochain_cohomology (C2,e2) (SUC n) = H2(k + &1) /\
              module r (H1 k) /\ module r (H2 k) /\ module r (H3 k) /\
              module r (H1(k + &1)) /\
              (!x. x IN group_carrier(FST(H1 k))
                   ==> (@y. y IN group_carrier(FST(H2 k)) /\
                            u k (@c. c IN x) IN y) =
                       cochain_cohomology_map (C2,e2) n cu x) /\
              (!x. x IN group_carrier(FST(H2 k))
                   ==> (@y. y IN group_carrier(FST(H3 k)) /\
                            v k (@c. c IN x) IN y) =
                       cochain_cohomology_map (C3,e3) n cv x) /\
              (!x. x IN group_carrier(FST(H1(k + &1)))
                   ==> (@y. y IN group_carrier(FST(H2(k + &1))) /\
                            u (k + &1) (@c. c IN x) IN y) =
                       cochain_cohomology_map (C2,e2) (SUC n) cu x) /\
              (!x. x IN group_carrier(FST(H3 k))
                   ==> (@y. y IN group_carrier(FST(H1(k + &1))) /\
                            ?a b. a IN y /\ b IN group_carrier(FST(X2 k)) /\
                                  v k b = (@z. z IN x) /\
                                  u (k + &1) a = d2 k b) =
                       cochain_connecting_map ((C1,e1),(C2,e2)) (cu,cv) n x) /\
              (!x z a b. x IN group_carrier(FST(H3 k)) /\ z IN x /\
                         a IN group_carrier(FST(X1(k + &1))) /\
                         b IN group_carrier(FST(X2 k)) /\
                         v k b = z /\ u (k + &1) a = d2 k b
                         ==> cochain_connecting_map ((C1,e1),(C2,e2)) (cu,cv)
                               n x =
                             right_coset (FST(X1(k + &1)))
                              (group_image (FST(X1 k),FST(X1(k + &1))) (d1 k))
                              a)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `f:num->int` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))
   (SPEC `k:int` MODULE_COMPLEX_INDEX_SHIFT) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULE_COMPLEX_SES_HOMOMORPHISMS) THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN
                      POP_ASSUM(ASSUME_TAC o GEN `n:num` o SYM o BETA_RULE o
                                C AP_THM `n:num`))
   [`C1 = \n. (X1:int->B group#(A->B->B)) ((f:num->int) n)`;
    `e1 = \n. (d1:int->B->B) ((f:num->int) n)`;
    `C2 = \n. (X2:int->C group#(A->C->C)) ((f:num->int) n)`;
    `e2 = \n. (d2:int->C->C) ((f:num->int) n)`;
    `C3 = \n. (X3:int->D group#(A->D->D)) ((f:num->int) n)`;
    `e3 = \n. (d3:int->D->D) ((f:num->int) n)`;
    `cu = \n. (u:int->B->C) ((f:num->int) n)`;
    `cv = \n. (v:int->C->D) ((f:num->int) n)`] THEN
  MAP_EVERY EXISTS_TAC
   [`C1:num->B group#(A->B->B)`; `e1:num->B->B`;
    `C2:num->C group#(A->C->C)`; `e2:num->C->C`;
    `C3:num->D group#(A->D->D)`; `e3:num->D->D`;
    `cu:num->B->C`; `cv:num->C->D`; `SUC 0`] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SHORT_EXACT_COCHAIN_SEQUENCE_PAIR; COCHAIN_COMPLEX_PAIR;
                 COCHAIN_HOMOMORPHISM_PAIR; GSYM INT_ADD_ASSOC];
    DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC
     (GEN_REWRITE_RULE I [SHORT_EXACT_COCHAIN_SEQUENCE_PAIR] th))] THEN
  REPLICATE_TAC 5
   (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COCHAIN_COHOMOLOGY_PAIR; COCHAIN_COCYCLES_PAIR;
                      COCHAIN_COBOUNDARIES_PAIR; module_on;
                      INT_ARITH `(a + &1) - &1:int = a`];
      DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  ASM_SIMP_TAC[MODULE_COCHAIN_COHOMOLOGY] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(C1:num->B group#(A->B->B),e1:num->B->B)`;
      `(C2:num->C group#(A->C->C),e2:num->C->C)`; `cu:num->B->C`; `SUC 0`]
     COCHAIN_COHOMOLOGY_MAP_SELECT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `(C2:num->C group#(A->C->C),e2:num->C->C)`;
      `(C3:num->D group#(A->D->D),e3:num->D->D)`; `cv:num->C->D`; `SUC 0`]
     COCHAIN_COHOMOLOGY_MAP_SELECT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `(C1:num->B group#(A->B->B),e1:num->B->B)`;
      `(C2:num->C group#(A->C->C),e2:num->C->C)`; `cu:num->B->C`;
      `SUC(SUC 0)`] COCHAIN_COHOMOLOGY_MAP_SELECT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `C1:num->B group#(A->B->B)`; `e1:num->B->B`;
      `C2:num->C group#(A->C->C)`; `e2:num->C->C`;
      `C3:num->D group#(A->D->D)`; `e3:num->D->D`;
      `cu:num->B->C`; `cv:num->C->D`; `SUC 0`]
     COCHAIN_CONNECTING_MAP_SELECT) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `C3:num->D group#(A->D->D)`; `e3:num->D->D`;
                   `SUC 0`] COCHAIN_COHOMOLOGY_CLASS_SELECT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:D->bool`; `z:D`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `C1:num->B group#(A->B->B)`; `e1:num->B->B`;
      `C2:num->C group#(A->C->C)`; `e2:num->C->C`;
      `C3:num->D group#(A->D->D)`; `e3:num->D->D`;
      `cu:num->B->C`; `cv:num->C->D`; `SUC 0`; `z:D`; `a:B`; `b:C`]
     COCHAIN_CONNECTING_MAP_CLASS) THEN
    ASM_REWRITE_TAC[COCHAIN_COHOMOLOGY_CLASS_PAIR;
                    COCHAIN_COBOUNDARIES_PAIR]]);;

let MODULE_COMPLEX_CONNECTING_MAP = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v H1 H3 k.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        (!j. H1 j =
             quotient_module
              (subgroup_generated (FST(X1 j))
                 (group_kernel (FST(X1 j),FST(X1(j + &1))) (d1 j)),SND(X1 j))
              (group_image (FST(X1(j - &1)),FST(X1 j)) (d1(j - &1)))) /\
        (!j. H3 j =
             quotient_module
              (subgroup_generated (FST(X3 j))
                 (group_kernel (FST(X3 j),FST(X3(j + &1))) (d3 j)),SND(X3 j))
              (group_image (FST(X3(j - &1)),FST(X3 j)) (d3(j - &1))))
        ==> module_homomorphism r (H3 k,H1(k + &1))
             (\x. (@y. y IN group_carrier(FST(H1(k + &1))) /\
                 ?a b. a IN y /\ b IN group_carrier(FST(X2 k)) /\
                       v k b = (@z. z IN x) /\ u (k + &1) a = d2 k b)) /\
            !x z a b. x IN group_carrier(FST(H3 k)) /\ z IN x /\
                      a IN group_carrier(FST(X1(k + &1))) /\
                      b IN group_carrier(FST(X2 k)) /\
                      v k b = z /\ u (k + &1) a = d2 k b
                      ==> a IN (@y. y IN group_carrier(FST(H1(k + &1))) /\
                 ?a b. a IN y /\ b IN group_carrier(FST(X2 k)) /\
                       v k b = (@z. z IN x) /\ u (k + &1) a = d2 k b)`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `X1:int->B group#(A->B->B)`; `d1:int->B->B`;
    `X2:int->C group#(A->C->C)`; `d2:int->C->C`;
    `X3:int->D group#(A->D->D)`; `d3:int->D->D`; `u:int->B->C`;
    `v:int->C->D`; `H1:int->(B->bool)group#(A->(B->bool)->B->bool)`;
    `\j. quotient_module
          (subgroup_generated (FST((X2:int->C group#(A->C->C)) j))
             (group_kernel (FST(X2 j),FST(X2(j + &1))) (d2 j)),SND(X2 j))
          (group_image (FST(X2(j - &1)),FST(X2 j)) (d2(j - &1)))`;
    `H3:int->(D->bool)group#(A->(D->bool)->D->bool)`; `k:int`]
   MODULE_COMPLEX_COCHAIN_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_GEN THEN
    EXISTS_TAC
     `cochain_connecting_map
       ((C1:num->B group#(A->B->B),e1:num->B->B),
        (C2:num->C group#(A->C->C),e2:num->C->C))
       (cu:num->B->C,cv:num->C->D) n` THEN
    ASM_SMT_TAC[COCHAIN_CONNECTING_MAP];
    REPEAT GEN_TAC THEN
    ASM_SMT_TAC[IN_RIGHT_COSET_SELF; SUBGROUP_GROUP_IMAGE;
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]]);;

let MODULE_COMPLEX_EXACTNESS_1 = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v H1 H2 H3 k.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        (!j. H1 j =
             quotient_module
              (subgroup_generated (FST(X1 j))
                 (group_kernel (FST(X1 j),FST(X1(j + &1))) (d1 j)),SND(X1 j))
              (group_image (FST(X1(j - &1)),FST(X1 j)) (d1(j - &1)))) /\
        (!j. H2 j =
             quotient_module
              (subgroup_generated (FST(X2 j))
                 (group_kernel (FST(X2 j),FST(X2(j + &1))) (d2 j)),SND(X2 j))
              (group_image (FST(X2(j - &1)),FST(X2 j)) (d2(j - &1)))) /\
        (!j. H3 j =
             quotient_module
              (subgroup_generated (FST(X3 j))
                 (group_kernel (FST(X3 j),FST(X3(j + &1))) (d3 j)),SND(X3 j))
              (group_image (FST(X3(j - &1)),FST(X3 j)) (d3(j - &1))))
        ==> module_exactness r (H1 k,H2 k,H3 k)
              ((\x. @y. y IN group_carrier(FST(H2 k)) /\ u k (@c. c IN x) IN y),
               (\x. @y. y IN group_carrier(FST(H3 k)) /\
                        v k (@c. c IN x) IN y))`,
REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `k:int` o
    MATCH_MP MODULE_COMPLEX_COCHAIN_SEQUENCE) THEN
  MATCH_MP_TAC MODULE_EXACTNESS_EQ THEN
  ASM_SMT_TAC[COCHAIN_COHOMOLOGY_EXACTNESS_1]);;

let MODULE_COMPLEX_EXACTNESS_2 = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v H1 H2 H3 k.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        (!j. H1 j =
             quotient_module
              (subgroup_generated (FST(X1 j))
                 (group_kernel (FST(X1 j),FST(X1(j + &1))) (d1 j)),SND(X1 j))
              (group_image (FST(X1(j - &1)),FST(X1 j)) (d1(j - &1)))) /\
        (!j. H2 j =
             quotient_module
              (subgroup_generated (FST(X2 j))
                 (group_kernel (FST(X2 j),FST(X2(j + &1))) (d2 j)),SND(X2 j))
              (group_image (FST(X2(j - &1)),FST(X2 j)) (d2(j - &1)))) /\
        (!j. H3 j =
             quotient_module
              (subgroup_generated (FST(X3 j))
                 (group_kernel (FST(X3 j),FST(X3(j + &1))) (d3 j)),SND(X3 j))
              (group_image (FST(X3(j - &1)),FST(X3 j)) (d3(j - &1))))
        ==> module_exactness r (H2 k,H3 k,H1(k + &1))
              ((\x. @y. y IN group_carrier(FST(H3 k)) /\ v k (@c. c IN x) IN y),
               (\x. (@y. y IN group_carrier(FST(H1(k + &1))) /\
                 ?a b. a IN y /\ b IN group_carrier(FST(X2 k)) /\
                       v k b = (@z. z IN x) /\ u (k + &1) a = d2 k b)))`,
REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `k:int` o
    MATCH_MP MODULE_COMPLEX_COCHAIN_SEQUENCE) THEN
  MATCH_MP_TAC MODULE_EXACTNESS_EQ THEN
  ASM_SMT_TAC[COCHAIN_COHOMOLOGY_EXACTNESS_2]);;

let MODULE_COMPLEX_EXACTNESS_3 = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v H1 H2 H3 k.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        (!j. H1 j =
             quotient_module
              (subgroup_generated (FST(X1 j))
                 (group_kernel (FST(X1 j),FST(X1(j + &1))) (d1 j)),SND(X1 j))
              (group_image (FST(X1(j - &1)),FST(X1 j)) (d1(j - &1)))) /\
        (!j. H2 j =
             quotient_module
              (subgroup_generated (FST(X2 j))
                 (group_kernel (FST(X2 j),FST(X2(j + &1))) (d2 j)),SND(X2 j))
              (group_image (FST(X2(j - &1)),FST(X2 j)) (d2(j - &1)))) /\
        (!j. H3 j =
             quotient_module
              (subgroup_generated (FST(X3 j))
                 (group_kernel (FST(X3 j),FST(X3(j + &1))) (d3 j)),SND(X3 j))
              (group_image (FST(X3(j - &1)),FST(X3 j)) (d3(j - &1))))
        ==> module_exactness r (H3 k,H1(k + &1),H2(k + &1))
              ((\x. (@y. y IN group_carrier(FST(H1(k + &1))) /\
                 ?a b. a IN y /\ b IN group_carrier(FST(X2 k)) /\
                       v k b = (@z. z IN x) /\ u (k + &1) a = d2 k b)),
                       (\x. @y. y IN group_carrier(FST(H2(k + &1))) /\
                                u (k + &1) (@c. c IN x) IN y))`,
REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `k:int` o
    MATCH_MP MODULE_COMPLEX_COCHAIN_SEQUENCE) THEN
  MATCH_MP_TAC MODULE_EXACTNESS_EQ THEN
  ASM_SMT_TAC[COCHAIN_COHOMOLOGY_EXACTNESS_3]);;


(* ------------------------------------------------------------------------- *)
(* Cochain maps commute with the Tate differential.                          *)
(* ------------------------------------------------------------------------- *)

(* For a G-module homomorphism u, group_cochain_map commutes with every face *)
(* of the bar complex (GROUP_TATE_FACE_COCHAIN_MAP), with the homology       *)
(* boundary (GROUP_TATE_BOUNDARY_COCHAIN_MAP) and with the Tate differential *)
(* in every degree (GROUP_TATE_DIFFERENTIAL_COCHAIN_MAP); the cochains of a  *)
(* short exact sequence are short exact (Algebra's                           *)
(* SHORT_EXACT_GROUP_COCHAINS).                                              *)

let GROUP_TATE_FACE_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u
    (EM:num->((num->K)->B)->(num->K)->B)
      (EN:num->((num->K)->C)->(num->K)->C) f m i s.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        (!i (f:(num->K)->B) (s:num->K).
           EM i f s =
           if i = 0
           then group_sum (FST M) (group_carrier G)
                 (\g. act (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST M) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        (!i (f:(num->K)->C) (s:num->K).
           EN i f s =
           if i = 0
           then group_sum (FST N) (group_carrier G)
                 (\g. act' (group_inv G g)
                          (f (\j. if j = 0 then g else s(j - 1))))
           else group_sum (FST N) (group_carrier G)
                 (\h. f (\l. if l < i - 1 then s l
                             else if l = i - 1 then h
                             else if l = i
                             then group_mul G (group_inv G h) (s(i - 1))
                             else s(l - 1)))) /\
        (!t. t IN group_tuples G m ==> f t IN group_carrier(FST M)) /\
        1 <= m /\ i <= m /\ s IN group_tuples G (m - 1)
        ==> u (EM i f s) = EN i (group_cochain_map G m u f) s`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "EM") (CONJUNCTS_THEN2 (LABEL_TAC "EN")
      STRIP_ASSUME_TAC)))))) THEN
  USE_THEN "EM" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "EN" (fun th -> REWRITE_TAC[th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B)) /\
                module r (N:C group#(A->C->C))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `m = SUC(m - 1)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  COND_CASES_TAC THENL
  [MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`;
    `group_carrier(G:K group)`;
    `\g. (act:K->B->B) (group_inv G g)
       ((f:(num->K)->B) (\j. if j = 0 then g else s(j - 1)))`]
   GROUP_SUM_MODULE_HOMOMORPHISM) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
     (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
                  check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) =
        "group_module" && rand(concl th) =
        `act:K->B->B` with Failure _ -> false))) THEN
        ASM_SMT_TAC[GROUP_INV; GROUP_TUPLES_CONS];
  (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `(\j. if j = 0 then g else (s:num->K)(j - 1)) IN
                  group_tuples G m` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_TUPLES_CONS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_cochain_map; RESTRICTION]) THEN
    (FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
                     (try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
                      "module_homomorphism" with Failure _ -> false)
     then STRIP_ASSUME_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `act':K->C->C`)) (concl th) && can
        (find_term ((=) `u:B->C`)) (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `f:(num->K)->B`)) (concl th) then MATCH_MP_TAC th else
        NO_TAC) THEN
  FIRST_ASSUM ACCEPT_TAC)];
   SUBGOAL_THEN `!h. h IN group_carrier G
       ==> (\l. if l < i - 1 then (s:num->K) l
                else if l = i - 1 then h
                else if l = i then group_mul G (group_inv G h) (s(i - 1))
                else s(l - 1)) IN group_tuples G m`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(let tm = `m = SUC(m - 1)` in fun th -> if concl th =
                tm then ONCE_REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC GROUP_TUPLES_INSERT THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`;
    `group_carrier(G:K group)`;
    `\h. (f:(num->K)->B) (\l. if l < i - 1 then (s:num->K) l
              else if l = i - 1 then h
              else if l = i then group_mul G (group_inv G h) (s(i - 1))
              else s(l - 1))`] GROUP_SUM_MODULE_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[group_cochain_map; RESTRICTION]]);;

let GROUP_TATE_BOUNDARY_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u
    (bdM:num->((num->K)->B)->(num->K)->B)
      (bdN:num->((num->K)->C)->(num->K)->C) m x.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        (!m (f:(num->K)->B).
           bdM m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        (!m (f:(num->K)->C).
           bdN m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST N)
                  (group_sum (FST N) (group_carrier G)
                    (\g. act' (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST N)
                    (group_sum (FST N) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST N))
                           (group_sum (FST N) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST N))
                     (group_sum (FST N) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        1 <= m /\ x IN group_carrier(FST(group_cochains G M m))
        ==> group_cochain_map G (m - 1) u (bdM m x) =
            bdN m (group_cochain_map G m u x)`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "bdM") (CONJUNCTS_THEN2 (LABEL_TAC "bdN")
      STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B)) /\
                module r (N:C group#(A->C->C))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `group_cochain_map (G:K group) m (u:B->C) (x:(num->K)->B) IN
                group_carrier(FST(group_cochains G (N:C group#(A->C->C)) m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COCHAIN_MAP_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_module_homomorphism]) THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(!t. t IN group_tuples G m
          ==> (x:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B)))) /\
                (!t t'. (!i. i < m ==> t i = t' i) ==> x t = x t')`
                  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(!t. t IN group_tuples G m ==> group_cochain_map (G:K group) m (u:B->C)
            (x:(num->K)->B) t IN group_carrier(FST(N:C group#(A->C->C)))) /\
                (!t t'. (!i. i < m ==> t i = t' i)
                        ==> group_cochain_map (G:K group) m (u:B->C)
                              (x:(num->K)->B) t = group_cochain_map G m u x t')`
                                STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\i (f:(num->K)->B) (s:num->K). if i =
     0 then group_sum (FST (M:B group#(A->B->B))) (group_carrier (G:K group))
       (\g. (act:K->B->B) (group_inv G g)
              (f (\j. if j = 0 then g else s(j - 1)))) else group_sum
                (FST (M:B group#(A->B->B))) (group_carrier G)
                  (\h. f (\l. if l < i - 1 then s l else if l = i -
                              1 then h else if l = i then group_mul G
                                (group_inv G h) (s(i - 1)) else s(l - 1)))`;
    `bdM:num->((num->K)->B)->(num->K)->B`; `x:(num->K)->B`; `m:num`]
   GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "bdM" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "UM" o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
    `\i (f:(num->K)->C) (s:num->K). if i =
     0 then group_sum (FST (N:C group#(A->C->C))) (group_carrier (G:K group))
       (\g. (act':K->C->C) (group_inv G g)
              (f (\j. if j = 0 then g else s(j - 1)))) else group_sum
                (FST (N:C group#(A->C->C))) (group_carrier G)
                  (\h. f (\l. if l < i - 1 then s l else if l = i -
                              1 then h else if l = i then group_mul G
                                (group_inv G h) (s(i - 1)) else s(l - 1)))`;
    `bdN:num->((num->K)->C)->(num->K)->C`;
    `group_cochain_map (G:K group) m (u:B->C) (x:(num->K)->B)`; `m:num`]
   GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "bdN" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "UN" o BETA_RULE)]) THEN
  (REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
  ASM_CASES_TAC `(s:num->K) IN group_tuples G (m - 1)` THENL
   [ALL_TAC;
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [group_cochain_map] THEN
    REWRITE_TAC[RESTRICTION;
                ASSUME `~((s:num->K) IN group_tuples G (m - 1))`] THEN
    USE_THEN "bdN"
      (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [th]) THEN
    REWRITE_TAC[RESTRICTION;
                ASSUME `~((s:num->K) IN group_tuples G (m - 1))`]] THEN
  USE_THEN "UN"
    (fun th -> REWRITE_TAC[MATCH_MP th
                             (ASSUME `(s:num->K) IN
                                      group_tuples G (m - 1)`)]) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [group_cochain_map] THEN
  REWRITE_TAC[RESTRICTION; ASSUME `(s:num->K) IN group_tuples G (m - 1)`] THEN
  USE_THEN "UM"
    (fun th -> REWRITE_TAC[MATCH_MP th
                             (ASSUME `(s:num->K) IN
                                      group_tuples G (m - 1)`)]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "group_module" &&
      rand(concl th) = `act:K->B->B` with Failure _ -> false)) THEN
  SUBGOAL_THEN
    `!i. i IN 0..m ==> (\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
     (FST (M:B group#(A->B->B))) (group_carrier (G:K group)) (\g. (act:K->B->B)
     (group_inv G g) (f (\j. if j = 0 then g else s(j - 1)))) else group_sum
     (FST (M:B group#(A->B->B))) (group_carrier G) (\h. f (\l. if l < i - 1
     then s l else if l = i - 1 then h else if l = i then group_mul G
     (group_inv G h) (s(i - 1)) else s(l - 1)))) i x s IN
     group_carrier(FST(M:B group#(A->B->B)))`
                                      (LABEL_TAC "EMC") THENL
   [ASM_SMT_TAC[GROUP_SUM];
    ALL_TAC]) THEN
  (W(fun (_,w) -> let t = rand(lhs w) in let F = rand t in
    MP_TAC(ISPECL [`r:A ring`;
                   `M:B group#(A->B->B)`;
                   `N:C group#(A->C->C)`;
                   `u:B->C`;
                   `0..m`; F]
      GROUP_SUM_MODULE_HOMOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; group_module_homomorphism; GROUP_SIGN_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MP_TAC(TATE_INSTANCE []
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`; `x:(num->K)->B`; `m:num`;
    `i:num`; `s:num->K`] GROUP_TATE_FACE_COCHAIN_MAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_NUMSEG];
    BETA_TAC THEN DISCH_TAC] THEN
  USE_THEN "EMC" (fun th -> MP_TAC(BETA_RULE(SPEC `i:num` th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_module_homomorphism]) THEN
  DISCH_THEN(MP_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  DISCH_THEN(fun th ->
               FIRST_X_ASSUM(fun c -> if
                               (try fst(dest_const(fst(strip_comb(rand(concl
                                      c))))) = "group_carrier" with Failure _ ->
                                      false) &&
      is_cond(lhand(concl c)) then
        REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV th) c] else
          NO_TAC)) THEN
  ASM_REWRITE_TAC[]));;

let GROUP_TATE_DIFFERENTIAL_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u
    (bdM:num->((num->K)->B)->(num->K)->B) (bdN:num->((num->K)->C)->(num->K)->C)
    (DM:int->((num->K)->B)->(num->K)->B)
      (DN:int->((num->K)->C)->(num->K)->C) deg.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        (!m (f:(num->K)->B).
           bdM m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST M)
                  (group_sum (FST M) (group_carrier G)
                    (\g. act (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST M)
                    (group_sum (FST M) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST M))
                           (group_sum (FST M) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST M))
                     (group_sum (FST M) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        (!m (f:(num->K)->C).
           bdN m f =
           RESTRICTION (group_tuples G (m - 1))
            (\s. group_mul (FST N)
                  (group_sum (FST N) (group_carrier G)
                    (\g. act' (group_inv G g)
                             (f (\i. if i = 0 then g else s(i - 1)))))
                  (group_mul (FST N)
                    (group_sum (FST N) (1..m - 1)
                      (\i. (if EVEN i then (\x. x) else group_inv (FST N))
                           (group_sum (FST N) (group_carrier G)
                             (\h. f (\l. if l < i - 1 then s l
                                         else if l = i - 1 then h
                                         else if l = i
                                         then group_mul G (group_inv G h)
                                                        (s(i - 1))
                                         else s(l - 1))))))
                    ((if EVEN m then (\x. x) else group_inv (FST N))
                     (group_sum (FST N) (group_carrier G)
                       (\g. f (\l. if l < m - 1 then s l else g))))))) /\
        (!j. deg j = if &0 <= j then num_of_int j else num_of_int(--j - &1)) /\
        (!j (f:(num->K)->B). DM j f =
               if &0 <= j then group_coboundary G M act (num_of_int j) f
               else if j = --(&1)
               then RESTRICTION (group_tuples G 0)
                      (\t. group_module_norm G M act (f t))
               else bdM (num_of_int(--j - &1)) f) /\
        (!j (f:(num->K)->C). DN j f =
               if &0 <= j then group_coboundary G N act' (num_of_int j) f
               else if j = --(&1)
               then RESTRICTION (group_tuples G 0)
                      (\t. group_module_norm G N act' (f t))
               else bdN (num_of_int(--j - &1)) f)
        ==> !j x. x IN group_carrier(FST(group_cochains G M (deg j)))
                  ==> group_cochain_map G (deg(j + &1)) u (DM j x) =
                      DN j (group_cochain_map G (deg j) u x)`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "bdM") (CONJUNCTS_THEN2 (LABEL_TAC "bdN")
      (CONJUNCTS_THEN2 (LABEL_TAC "deg")
         (CONJUNCTS_THEN2 (LABEL_TAC "DM") (LABEL_TAC "DN"))))))))) THEN
  X_GEN_TAC `j:int` THEN
  REPEAT_TCL DISJ_CASES_THEN
    (fun th -> try (X_CHOOSE_THEN `n:num` SUBST1_TAC th) with _ ->
       SUBST1_TAC th)
    (SPEC `j:int` GROUP_TATE_INT_CASES) THEN
  X_GEN_TAC `x:(num->K)->B` THEN DISCH_TAC) THENL
  [(UNDISCH_TAC
      `(x:(num->K)->B) IN
       group_carrier(FST(group_cochains G (M:B group#(A->B->B))
                           (deg(&(SUC n):int))))` THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["deg"; "DM"; "DN"] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_POS; NUM_OF_INT_OF_NUM; GSYM ADD1] THEN
  DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_COBOUNDARY_COCHAIN_MAP THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);
   (UNDISCH_TAC
      `(x:(num->K)->B) IN
       group_carrier(FST(group_cochains G (M:B group#(A->B->B))
                           (deg(&0:int))))` THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["deg"; "DM"; "DN"] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_POS; NUM_OF_INT_OF_NUM; ADD_CLAUSES; ONE] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_COBOUNDARY_COCHAIN_MAP THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);
   (UNDISCH_TAC
      `(x:(num->K)->B) IN
       group_carrier(FST(group_cochains G (M:B group#(A->B->B))
                           (deg(-- &1:int))))` THEN
  REWRITE_TAC[INT_ARITH `-- &1 + &1:int = &0`] THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["deg"; "DM"; "DN"] THEN
  REWRITE_TAC[INT_ARITH `~(&0:int <= -- &1)`; INT_ARITH
                `--(-- &1) - &1:int = &0`; INT_POS; NUM_OF_INT_OF_NUM] THEN
  DISCH_TAC) THEN (REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]) THEN
  (SUBGOAL_THEN `module r (M:B group#(A->B->B)) /\
                 module r (N:C group#(A->C->C))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_COCHAINS];
    ALL_TAC]) THEN (RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
                  (try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
                   "module_homomorphism" with Failure _ -> false)
     then STRIP_ASSUME_TAC th else NO_TAC) THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`;
    `group_carrier(G:K group)`; `\g. (act:K->B->B) g ((x:(num->K)->B) t)`]
   GROUP_SUM_MODULE_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ACTION];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `act':K->C->C`)) (concl th) && can
        (find_term ((=) `u:B->C`)) (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[]);
   (UNDISCH_TAC
      `(x:(num->K)->B) IN
       group_carrier(FST(group_cochains G (M:B group#(A->B->B))
                           (deg(-- &(n + 2):int))))` THEN
  REWRITE_TAC[GROUP_TATE_INT_FACTS] THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["deg"; "DM"; "DN"] THEN
  REWRITE_TAC[GROUP_TATE_INT_FACTS; NUM_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`;
    `bdM:num->((num->K)->B)->(num->K)->B`;
    `bdN:num->((num->K)->C)->(num->K)->C`; `n + 1`; `x:(num->K)->B`]
   GROUP_TATE_BOUNDARY_COCHAIN_MAP) THEN
  REWRITE_TAC[ADD_SUB; ARITH_RULE `1 <= n + 1`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[])]);;

(* Takes the names for M1, M2, M3 and assumes, for each group of the list,   *)
(* that the three differentials are differentials of complexes and that u    *)
(* and v commute with them.                                                  *)

let TATE_SES_FACTS_TAC gs =
  let inst ms = allpairs (fun g m -> `r:A ring` :: g :: m) gs ms in
  TATE_NAMES_TAC "1" [`M1:B group#(A->B->B)`; `act1:K->B->B`] THEN
  TATE_NAMES_TAC "2" [`M2:C group#(A->C->C)`; `act2:K->C->C`] THEN
  TATE_NAMES_TAC "3" [`M3:D group#(A->D->D)`; `act3:K->D->D`] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL)
   (inst [[`M1:B group#(A->B->B)`; `act1:K->B->B`];
          [`M2:C group#(A->C->C)`; `act2:K->C->C`];
          [`M3:D group#(A->D->D)`; `act3:K->D->D`]]) THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL_COCHAIN_MAP)
   (inst [[`M1:B group#(A->B->B)`; `act1:K->B->B`; `M2:C group#(A->C->C)`;
           `act2:K->C->C`; `u:B->C`];
          [`M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
           `act3:K->D->D`; `v:C->D`]]);;


(* ------------------------------------------------------------------------- *)
(* Induced maps and the long exact sequence of Tate cohomology.              *)
(* ------------------------------------------------------------------------- *)

(* GROUP_TATE_COHOMOLOGY_MAP: group_tate_cohomology_map is r-linear and      *)
(* sends a representative's image into the image class.                      *)
(* GROUP_TATE_COHOMOLOGY_LONG_EXACT_SEQUENCE: for a short exact sequence of  *)
(* G-modules and every k, Hhat^k(M1) -> Hhat^k(M2) -> Hhat^k(M3) ->          *)
(* Hhat^(k+1)(M1) -> Hhat^(k+1)(M2) is exact, Algebra's                      *)
(* GROUP_COHOMOLOGY_LONG_EXACT_SEQUENCE in every degree. Each instantiates   *)
(* the complex layer at the Tate complex, whose cohomology                   *)
(* group_tate_cohomology is by its definition.                               *)

let GROUP_TATE_COHOMOLOGY_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u k.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u
        ==> module_homomorphism r
             (group_tate_cohomology G M act k,group_tate_cohomology G N act' k)
             (group_tate_cohomology_map G N act' k u) /\
            !x c. x IN group_carrier(FST(group_tate_cohomology G M act k)) /\
                  c IN x
                  ==> group_cochain_map G
                        (if &0 <= k then num_of_int k else num_of_int(--k - &1))
                          u c IN
                      group_tate_cohomology_map G N act' k u x`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  TATE_NAMES_TAC "'" [`N:C group#(A->C->C)`; `act':K->C->C`] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL)
   [[`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`];
    [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`]] THEN
  TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL_COCHAIN_MAP [`r:A ring`; `G:K group`;
                                                     `M:B group#(A->B->B)`;
                                                     `act:K->B->B`;
                                                     `N:C group#(A->C->C)`;
                                                     `act':K->C->C`;
                                                     `u:B->C`]) THEN
  (MP_TAC(ISPECL
   [`r:A ring`;
    `\j:int. group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. group_tate_cohomology (G:K group) (M:B group#(A->B->B))
       (act:K->B->B) j`;
    `\j:int. group_cochains (G:K group) (N:C group#(A->C->C))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D':K group->int->((num->K)->C)->(num->K)->C) G`;
    `\j:int. group_tate_cohomology (G:K group) (N:C group#(A->C->C))
       (act':K->C->C) j`;
    `\j:int. group_cochain_map (G:K group)
       (if &0 <= j then num_of_int j else num_of_int(--j - &1)) (u:B->C)`;
    `k:int`] MODULE_COMPLEX_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; GROUP_MODULE_IMP_MODULE;
      MODULE_HOMOMORPHISM_GROUP_COCHAIN_MAP; GROUP_MODULE_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    BETA_TAC THEN STRIP_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    ASM_SIMP_TAC[group_tate_cohomology_map];
    ASM_SIMP_TAC[group_tate_cohomology_map]]));;

let GROUP_TATE_COHOMOLOGY_LONG_EXACT_SEQUENCE = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\ FINITE(group_carrier G) /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> !k. module_exactness r
                 (group_tate_cohomology G M1 act1 k,
                  group_tate_cohomology G M2 act2 k,
                  group_tate_cohomology G M3 act3 k)
                 (group_tate_cohomology_map G M2 act2 k u,
                  group_tate_cohomology_map G M3 act3 k v) /\
                module_exactness r
                 (group_tate_cohomology G M2 act2 k,
                  group_tate_cohomology G M3 act3 k,
                  group_tate_cohomology G M1 act1 (k + &1))
                 (group_tate_cohomology_map G M3 act3 k v,
                  group_tate_connecting_map G (M1,M2) (act1,act2) (u,v) k) /\
                module_exactness r
                 (group_tate_cohomology G M3 act3 k,
                  group_tate_cohomology G M1 act1 (k + &1),
                  group_tate_cohomology G M2 act2 (k + &1))
                 (group_tate_connecting_map G (M1,M2) (act1,act2) (u,v) k,
                  group_tate_cohomology_map G M2 act2 (k + &1) u)`,
  (REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  TATE_SES_FACTS_TAC [`G:K group`] THEN
  X_GEN_TAC `k:int`) THEN
  (REPEAT CONJ_TAC THENL
   map (fun exact ->
     MP_TAC(ISPECL
      (`r:A ring` :: TATE_SES_TERMS `G:K group` @
       [`\j:int. group_tate_cohomology (G:K group) (M1:B group#(A->B->B))
          (act1:K->B->B) j`;
       `\j:int. group_tate_cohomology (G:K group) (M2:C group#(A->C->C))
          (act2:K->C->C) j`;
       `\j:int. group_tate_cohomology (G:K group) (M3:D group#(A->D->D))
          (act3:K->D->D) j`;
       `k:int`])
       exact) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; SHORT_EXACT_GROUP_COCHAINS;
         GROUP_MODULE_IMP_MODULE] THEN
       TATE_UNFOLD_TAC THEN
       REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
       BETA_TAC THEN DISCH_THEN(fun th ->
         MATCH_MP_TAC MODULE_EXACTNESS_SUBST THEN
         MAP_EVERY EXISTS_TAC
          [lhand(rand(concl th)); rand(rand(concl th))] THEN
         ASM_REWRITE_TAC[th])] THEN
     CONJ_TAC THEN ONCE_REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
     TATE_UNFOLD_TAC THEN
     REWRITE_TAC[group_tate_cohomology_map; group_tate_connecting_map; LET_DEF;
                 LET_END_DEF])
    [MODULE_COMPLEX_EXACTNESS_1; MODULE_COMPLEX_EXACTNESS_2;
     MODULE_COMPLEX_EXACTNESS_3]));;


(* ------------------------------------------------------------------------- *)
(* The bridges in positive degrees.                                          *)
(* ------------------------------------------------------------------------- *)

(* In degrees n >= 1, where Hhat^n is group_cohomology: the induced map is   *)
(* group_cohomology_map (GROUP_TATE_COHOMOLOGY_MAP_POSITIVE) and restriction *)
(* is group_cohomology_restriction                                           *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION_POSITIVE). These are the bridges of    *)
(* these two maps.                                                           *)

let GROUP_TATE_COHOMOLOGY_MAP_POSITIVE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
   (act':K->C->C) u n x.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\ ~(n = 0) /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_tate_cohomology_map G N act' (&n) u x =
            group_cohomology_map G N act' n u x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_tate_cohomology_map; group_cohomology_map; GROUP_COHOMOLOGY_CLASS_ALT; INT_POS;
    NUM_OF_INT_OF_NUM; GROUP_TATE_COHOMOLOGY_POSITIVE] THEN
  ABBREV_TAC `c = @c:(num->K)->B. c IN x` THEN
  MP_TAC(ISPECL
   [`subgroup_generated (FST(group_cochains G (M:B group#(A->B->B)) n))
       (group_cocycles G M (act:K->B->B) n)`;
    `group_coboundaries G (M:B group#(A->B->B)) (act:K->B->B) n`;
    `x:((num->K)->B)->bool`] QUOTIENT_GROUP_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[group_cohomology; module_on; quotient_module;
      SUBMODULE_GROUP_COBOUNDARIES_COCYCLES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_COCYCLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_cohomology;
    module_on; quotient_module; QUOTIENT_GROUP_SELECT_CLASS; SUBMODULE_GROUP_COBOUNDARIES_COCYCLES;
    GROUP_COCHAIN_MAP_COCYCLES]);;

let GROUP_TATE_COHOMOLOGY_RESTRICTION_POSITIVE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n x.
        group_module r G M act /\ ~(n = 0) /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_tate_cohomology_restriction G h M act (&n) x =
            group_cohomology_restriction G h M act n x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_tate_cohomology_restriction; INT_POS; NUM_OF_INT_OF_NUM;
    GROUP_TATE_COHOMOLOGY_POSITIVE] THEN
  ABBREV_TAC `c = @c:(num->K)->B. c IN x` THEN
  MP_TAC(ISPECL
   [`subgroup_generated (FST(group_cochains G (M:B group#(A->B->B)) n))
       (group_cocycles G M (act:K->B->B) n)`;
    `group_coboundaries G (M:B group#(A->B->B)) (act:K->B->B) n`;
    `x:((num->K)->B)->bool`] QUOTIENT_GROUP_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[group_cohomology; module_on; quotient_module;
      SUBMODULE_GROUP_COBOUNDARIES_COCYCLES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:(num->K)->B) IN
                group_cocycles G (M:B group#(A->B->B)) (act:K->B->B) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_GROUP_COCYCLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `x:((num->K)->B)->bool`
    then SUBST1_TAC(SYM th) else NO_TAC) THEN
  MP_TAC(SPEC_ALL GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_cohomology; module_on; quotient_module] THEN
  MATCH_MP_TAC QUOTIENT_GROUP_SELECT_CLASS THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
   SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
   SUBGROUP_GROUP_COCYCLES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; GROUP_MODULE_SUBGROUP_GENERATED] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `\x:K. x`; `\x:B. x`; `n:num`; `c:(num->K)->B`]
   GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID;
    GROUP_MODULE_SUBGROUP_GENERATED; group_compatible_cochain_map; o_DEF; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Sums over left cosets and over tuples of cosets.                          *)
(* ------------------------------------------------------------------------- *)

(* For a subgroup h of a finite group G, a sum over G is a sum over the left *)
(* cosets Y of h of the sums over h of ff(r(Y) y), r(Y) = @g. g IN Y         *)
(* (GROUP_SUM_LEFT_COSET_DECOMPOSITION), also with a right factor b or in    *)
(* the form a y r(Y)^-1 (_RIGHT, _INV); a sum over a set closed under        *)
(* inverses may be reindexed by the inverse (GROUP_SUM_INV_REINDEX). The     *)
(* coset tuples CT(m) (X_0..X_m left cosets of h, X_i = {} for i > m) form a *)
(* finite set (FINITE_COSET_TUPLES); a sum over CT(0) is a sum over the      *)
(* cosets (GROUP_SUM_COSET_TUPLES_0); a sum over CT(m+1) is a sum over CT(m) *)
(* of the sums over a coset inserted at a position i <= m+1                  *)
(* (GROUP_SUM_COSET_TUPLES_INSERT, and with a sum over h exchanged           *)
(* GROUP_SUM_SWAP_COSET_TUPLES_INSERT); a sum over G inside a sum over CT(m) *)
(* decomposes over the cosets (GROUP_SUM_COSET_TUPLES_DECOMPOSITION_RIGHT,   *)
(* _INV). GROUP_MODULE_ACT_ACT_EQ: equal products act equally;               *)
(* GROUP_SUM_ACT_SIGN_SWAP: a sum of actions exchanges with a signed sum.    *)

let GROUP_SUM_LEFT_COSET_DECOMPOSITION = prove
 (`!(A:C group) G h (ff:K->C).
        abelian_group A /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!g. g IN group_carrier G ==> ff g IN group_carrier A)
        ==> group_sum A (group_carrier G) ff =
            group_sum A {left_coset G g h |g| g IN group_carrier G}
             (\Y. group_sum A h (\y. ff(group_mul G (@g. g IN Y) y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE (h:K->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. Y IN {left_coset G g h |g| g IN group_carrier (G:K group)}
        ==> (@g. g IN Y) IN group_carrier G`
  (LABEL_TAC "repG") THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SMT_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y y. Y IN {left_coset G g h |g| g IN group_carrier (G:K group)} /\ y IN h
          ==> group_mul G (@g. g IN Y) y IN group_carrier G /\
              group_mul G (@g. g IN Y) y IN Y`
  (LABEL_TAC "mem") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[LEFT_COSET_REPRESENTATIVE; GROUP_MUL; IN_LEFT_COSET; GROUP_MUL_ASSOC; GROUP_INV;
      GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT
               (rand gl))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `group_sum A (IMAGE (\(Y,y). group_mul G (@g:K. g IN Y) y) {Y,y | Y IN
    {left_coset G g h |g| g IN group_carrier (G:K group)} /\ y IN h}) (ff:K->C)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:K` THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `left_coset G (x:K) h` THEN
      ASM_SMT_TAC[LEFT_COSET_REPRESENTATIVE; GROUP_MUL_RINV_CANCEL; IN_LEFT_COSET;
        IN_LEFT_COSET_SELF]];
    ALL_TAC] THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) GROUP_SUM_IMAGE (lhand gl))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`Y:K->bool`; `y:K`; `Y':K->bool`; `y':K`]
                        THEN STRIP_TAC THEN
    USE_THEN "mem" (MP_TAC o SPECL [`Y:K->bool`; `y:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mem" (MP_TAC o SPECL [`Y':K->bool`; `y':K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `Y':K->bool = Y` SUBST_ALL_TAC THENL
     [UNDISCH_TAC
        `Y IN {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
      UNDISCH_TAC `Y' IN
                   {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:K`
                   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:K`
                   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      ASM_SIMP_TAC[LEFT_COSETS_EQ; DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
      EXISTS_TAC `group_mul G (@g. g IN left_coset G a h) (y:K)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let GROUP_SUM_LEFT_COSET_DECOMPOSITION_RIGHT = prove
 (`!(A:C group) G h (ff:K->C) b.
        abelian_group A /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        b IN group_carrier G /\
        (!g. g IN group_carrier G ==> ff g IN group_carrier A)
        ==> group_sum A (group_carrier G) ff =
            group_sum A {left_coset G g h |g| g IN group_carrier G}
             (\Y. group_sum A h
                   (\y. ff(group_mul G (group_mul G (@g. g IN Y) y) b)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `A:C group`; `b:K`; `ff:K->C`] GROUP_SUM_RIGHT_TRANSLATE) THEN
  ASM_SMT_TAC[GROUP_SUM_LEFT_COSET_DECOMPOSITION; GROUP_MUL]);;

let GROUP_SUM_LEFT_COSET_DECOMPOSITION_INV = prove
 (`!(A:C group) G h (ff:K->C) a.
        abelian_group A /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        a IN group_carrier G /\
        (!g. g IN group_carrier G ==> ff g IN group_carrier A)
        ==> group_sum A (group_carrier G) ff =
            group_sum A {left_coset G g h |g| g IN group_carrier G}
             (\Y. group_sum A h
                   (\y. ff(group_mul G a
                             (group_mul G y (group_inv G (@g. g IN Y))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`G:K group`; `A:C group`; `a:K`; `ff:K->C`] GROUP_SUM_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`A:C group`; `G:K group`; `\g. (ff:K->C)(group_mul G a g)`;
    `group_carrier(G:K group)`] GROUP_SUM_INV_REINDEX) THEN
  ASM_SIMP_TAC[SUBSET_REFL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`A:C group`; `G:K group`; `h:K->bool`;
                 `\g. (ff:K->C)(group_mul G a (group_inv G g))`]
   GROUP_SUM_LEFT_COSET_DECOMPOSITION) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`A:C group`; `G:K group`;
                 `\y. (ff:K->C)(group_mul G a (group_mul G y
            (group_inv G (@g. g IN left_coset G x h))))`;
                 `h:K->bool`] GROUP_SUM_INV_REINDEX) THEN
  ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_SUM_EQ; GROUP_INV_MUL; LEFT_COSET_REPRESENTATIVE]);;

let FINITE_COSET_TUPLES = prove
 (`!G (h:K->bool) m.
        FINITE(group_carrier G)
        ==> FINITE {X:num->K->bool |
                    (!i. i <= m ==> X i IN
                         {left_coset G g h |g| g IN group_carrier G}) /\
                                     (!i. m < i ==> X i = {})}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{X:num->K->bool | IMAGE X {i | i <= m} SUBSET
               {left_coset G g h |g| g IN group_carrier G} /\
                                {j | ~(X j = (\i:num. {}:K->bool) j)} SUBSET
                                {i | i <= m}}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICTED_FUNSPACE; FINITE_NUMSEG_LE; SIMPLE_IMAGE; FINITE_IMAGE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[]]);;

(* The chosen representative of an entry of a tuple of left cosets lies in   *)
(* the group.                                                                *)

let GROUP_COSET_TUPLES_REPRESENTATIVE = prove
 (`!G (h:K->bool).
        h subgroup_of G
        ==> !n X q. X IN
                    {X:num->K->bool |
                     (!i. i <= n
                          ==> X i IN {left_coset G g h |g|
                                      g IN group_carrier G}) /\
                     (!i. n < i ==> X i = {})} /\
                    q <= n
                    ==> (@g:K. g IN X q) IN group_carrier G`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
              (CONJUNCTS_THEN2 (MP_TAC o SPEC `q:num`) (K ALL_TAC))
              ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE]);;

let GROUP_SUM_COSET_TUPLES_0 = prove
 (`!(A:C group) G (h:K->bool) (ff:(num->K->bool)->C).
        abelian_group A
        ==> group_sum A
              {X:num->K->bool |
               (!i. i <= 0 ==> X i IN
                    {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
                    (!i. 0 < i ==> X i = {})} ff =
            group_sum A {left_coset G g h |g| g IN group_carrier (G:K group)}
              (\Y. ff (\l. if l = 0 then Y else {}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A:C group`; `\Y:K->bool. (\l:num. if l = 0 then Y else {})`;
    `ff:(num->K->bool)->C`;
    `{left_coset G g h |g| g IN group_carrier (G:K group)}`]
   GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC `cs = {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `X:num->K->bool` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(X:num->K->bool) 0` THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let GROUP_SUM_COSET_TUPLES_INSERT = prove
 (`!(A:C group) G (h:K->bool) m i (ff:(num->K->bool)->C).
        abelian_group A /\ FINITE(group_carrier G) /\ i <= SUC m /\
        (!X. X IN {X:num->K->bool |
                   (!i. i <= SUC m
                        ==> X i IN {left_coset G g h |g| g IN
                                    group_carrier (G:K group)}) /\
                                    (!i. SUC m < i ==> X i = {})}
                                    ==> ff X IN group_carrier A)
        ==> group_sum A
              {X:num->K->bool |
               (!i. i <= SUC m
                    ==> X i IN {left_coset G g h |g| g IN
                                group_carrier (G:K group)}) /\
                                (!i. SUC m < i ==> X i = {})} ff =
            group_sum A {X:num->K->bool |
                         (!i. i <= m ==> X i IN
                              {left_coset G g h |g| g IN group_carrier
                                 (G:K group)}) /\ (!i. m < i ==> X i = {})}
             (\X. group_sum A
                    {left_coset G g h |g| g IN group_carrier (G:K group)}
                      (\Y. ff (\l. if l < i then X l else if l =
                                   i then Y else X(l - 1))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `cs = {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
  SUBGOAL_THEN
    `!p. FINITE {X:num->K->bool | (!i. i <= p ==> X i IN cs) /\
                 (!i. p < i ==> X i = {})}` (LABEL_TAC "fin") THENL
   [X_GEN_TAC `p:num` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{X:num->K->bool | IMAGE X {i | i <= p} SUBSET cs /\
                                  {j | ~(X j = (\i:num. {}:K->bool) j)} SUBSET
                                  {i | i <= p}}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICTED_FUNSPACE; FINITE_NUMSEG_LE];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!X Y. X IN {X:num->K->bool | (!i. i <= m ==> X i IN cs) /\
                 (!i. m < i ==> X i = {})} /\ Y IN cs
                 ==> (\l. if l < i then X l else if l = i then Y else X(l - 1))
                     IN {X:num->K->bool | (!i. i <= SUC m ==> X i IN cs) /\
                         (!i. SUC m < i ==> X i = {})}`
                           (LABEL_TAC "insmem") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT
               (rand gl))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`X:num->K->bool`; `Y:K->bool`]
                                               THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `group_sum A (IMAGE (\(X,Y). (\l. if l < i then X l else if l = i then Y else
    X(l - 1))) {X,Y | X IN {X:num->K->bool | (!i. i <= m ==> X i IN cs) /\ (!i. m < i ==> X i = {})}
    /\ Y IN cs}) (ff:(num->K->bool)->C)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Z:num->K->bool` THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN USE_THEN "insmem" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      EXISTS_TAC `\l. if l < i then (Z:num->K->bool) l else Z(SUC l)` THEN
      EXISTS_TAC `(Z:num->K->bool) i` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) GROUP_SUM_IMAGE (lhand gl))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`X:num->K->bool`; `Y:K->bool`; `X':num->K->bool`;
                         `Y':K->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN ASM_CASES_TAC `l:num < i` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `SUC l`) THEN
        ASM_SIMP_TAC[ARITH_RULE `~(l < i) ==> ~(SUC l < i) /\ ~(SUC l = i)`;
                     SUC_SUB1]];
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN REWRITE_TAC[LT_REFL]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let GROUP_SUM_SWAP_COSET_TUPLES_INSERT = prove
 (`!(A:C group) G (h:K->bool) m i (ph:(num->K->bool)->K->C).
        abelian_group A /\ FINITE(group_carrier G) /\
        h SUBSET group_carrier G /\ i <= SUC m /\
        (!X y. X IN {X:num->K->bool |
                     (!i. i <= SUC m ==> X i IN
                          {left_coset G g h |g| g IN group_carrier G}) /\
                                      (!i. SUC m < i ==> X i = {})} /\ y IN h
               ==> ph X y IN group_carrier A)
        ==> group_sum A h
              (\y. group_sum A
                     {X:num->K->bool |
                      (!i. i <= SUC m ==> X i IN
                           {left_coset G g h |g| g IN group_carrier G}) /\
                                                            (!i. SUC m < i
                                                                 ==> X i = {})}
                                                                       (\X. ph
                                                                         X y)) =
            group_sum A {X:num->K->bool |
                         (!i. i <= m ==> X i IN
                              {left_coset G g h |g| g IN group_carrier G}) /\
                                         (!i. m < i ==> X i = {})}
             (\X. group_sum A {left_coset G g h |g| g IN group_carrier G}
                   (\Y. group_sum A h
                         (\y. ph (\l. if l < i then X l else if l =
                                      i then Y else X(l - 1)) y)))`,
  REPEAT STRIP_TAC THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP (lhand gl))) THEN
  ASM_SIMP_TAC[FINITE_COSET_TUPLES; FINITE_SUBSET; GROUP_SUM_COSET_TUPLES_INSERT; GROUP_SUM]);;

let GROUP_SUM_COSET_TUPLES_DECOMPOSITION_RIGHT = prove
 (`!(A:C group) G h m (ps:(num->K->bool)->K->C) (bf:(num->K->bool)->K).
        abelian_group A /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!X. X IN {X:num->K->bool |
                   (!i. i <= m ==> X i IN
                        {left_coset G g h |g| g IN group_carrier G}) /\
                                    (!i. m < i ==> X i = {})}
                                    ==> bf X IN group_carrier G) /\
        (!X w. X IN {X:num->K->bool |
                     (!i. i <= m ==> X i IN
                          {left_coset G g h |g| g IN group_carrier G}) /\
                                      (!i. m < i ==> X i = {})} /\
                                      w IN group_carrier G
               ==> ps X w IN group_carrier A)
        ==> group_sum A
              {X:num->K->bool |
               (!i. i <= m ==> X i IN
                    {left_coset G g h |g| g IN group_carrier G}) /\
                                         (!i. m < i ==> X i = {})}
             (\X. group_sum A (group_carrier G) (ps X)) =
            group_sum A {X:num->K->bool |
                         (!i. i <= m ==> X i IN
                              {left_coset G g h |g| g IN group_carrier G}) /\
                                         (!i. m < i ==> X i = {})}
             (\X. group_sum A {left_coset G g h |g| g IN group_carrier G}
                   (\Y. group_sum A h
                         (\y. ps X (group_mul G
                                      (group_mul G (@g. g IN Y) y) (bf X)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `X:num->K->bool` THEN ASM_SMT_TAC[GROUP_SUM_LEFT_COSET_DECOMPOSITION_RIGHT]);;

let GROUP_SUM_COSET_TUPLES_DECOMPOSITION_INV = prove
 (`!(A:C group) G h m (ps:(num->K->bool)->K->C) (af:(num->K->bool)->K).
        abelian_group A /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!X. X IN {X:num->K->bool |
                   (!i. i <= m ==> X i IN
                        {left_coset G g h |g| g IN group_carrier G}) /\
                                    (!i. m < i ==> X i = {})}
                                    ==> af X IN group_carrier G) /\
        (!X w. X IN {X:num->K->bool |
                     (!i. i <= m ==> X i IN
                          {left_coset G g h |g| g IN group_carrier G}) /\
                                      (!i. m < i ==> X i = {})} /\
                                      w IN group_carrier G
               ==> ps X w IN group_carrier A)
        ==> group_sum A
              {X:num->K->bool |
               (!i. i <= m ==> X i IN
                    {left_coset G g h |g| g IN group_carrier G}) /\
                                         (!i. m < i ==> X i = {})}
             (\X. group_sum A (group_carrier G) (ps X)) =
            group_sum A {X:num->K->bool |
                         (!i. i <= m ==> X i IN
                              {left_coset G g h |g| g IN group_carrier G}) /\
                                         (!i. m < i ==> X i = {})}
             (\X. group_sum A {left_coset G g h |g| g IN group_carrier G}
                   (\Y. group_sum A h
                         (\y. ps X (group_mul G (af X)
                                      (group_mul G y
                                         (group_inv G (@g. g IN Y)))))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `X:num->K->bool` THEN ASM_SMT_TAC[GROUP_SUM_LEFT_COSET_DECOMPOSITION_INV]);;

let GROUP_MODULE_ACT_ACT_EQ = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) a b c d x.
        group_module r G M act /\
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        x IN group_carrier(FST M) /\ group_mul G a b = group_mul G c d
        ==> act a (act b x) = act c (act d x)`,
  ASM_SMT_TAC[GROUP_MODULE_ACTION]);;

let GROUP_SUM_ACT_SIGN_SWAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (k:I->bool) (l:num->bool) (a:I->K)
     (z:I->num->B).
        group_module r G M act /\ FINITE k /\ FINITE l /\
        (!x. x IN k ==> a x IN group_carrier G) /\
        (!x j. x IN k /\ j IN l ==> z x j IN group_carrier(FST M))
        ==> group_sum (FST M) k
             (\x. act (a x) (group_sum (FST M) l
                    (\j. (if EVEN j then (\x. x) else group_inv (FST M))
                           (z x j)))) =
            group_sum (FST M) l
             (\j. (if EVEN j then (\x. x) else group_inv (FST M))
                  (group_sum (FST M) k (\x. act (a x) (z x j))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `!j x. x IN group_carrier(FST(M:B group#(A->B->B)))
                      ==> (if EVEN j then (\x. x) else group_inv (FST M)) x IN
                          group_carrier(FST M)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) k
     (\x. group_sum (FST M) l
           (\j. (if EVEN j then (\x. x) else group_inv (FST M))
                  ((act:K->B->B) (a x) ((z:I->num->B) x j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:I` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `(a:I->K) x`; `l:num->bool`;
      `\j. (if EVEN j then (\x. x) else group_inv (FST(M:B group#(A->B->B))))
         ((z:I->num->B) x j)`] GROUP_MODULE_ACT_GROUP_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP (lhand gl))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GROUP_SIGN_GROUP_SUM]);;


(* ------------------------------------------------------------------------- *)
(* Restriction in degrees k < 0: the transfer and the homology boundary.     *)
(* ------------------------------------------------------------------------- *)

(* In degree k = -m-1 restriction sends a chain f of G to the chain of h w   *)
(* |-> sum over X in CT(m) of r(X_0)^-1 f(i |-> r(X_i) w_i r(X_(i+1))^-1).   *)
(* Face by face it commutes with the homology boundary: the face 0           *)
(* (GROUP_TATE_TRANSFER_FACE_0) and the faces 1 <= i <= m+1                  *)
(* (GROUP_TATE_TRANSFER_FACE, with the group identity                        *)
(* GROUP_TATE_FACE_IDENTITY), by inserting the coset of the new entry and    *)
(* decomposing over it; the signed sums follow                               *)
(* (GROUP_TATE_TRANSFER_SIGNED_SUM), so the transfer commutes with the       *)
(* boundary (GROUP_TATE_TRANSFER_BOUNDARY). The tactic TATE_TR_MEM_TAC below *)
(* is local to these proofs and the linearity of the transfer.               *)

let TATE_TR_MEM_TAC n =
  REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC GROUP_INV ORELSE
         (COND_CASES_TAC THEN ASM_REWRITE_TAC[])) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "rep" MATCH_MP_TAC THEN EXISTS_TAC n THEN
         ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
         FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
         ASM_ARITH_TAC];;

let GROUP_TATE_TRANSFER_FACE_0 = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (f:(num->K)->B) m (s:num->K).
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!t. t IN group_tuples G (SUC m) ==> f t IN group_carrier(FST M)) /\
        (!i. i < m ==> s i IN h)
        ==> group_sum (FST M) h
              (\y. act (group_inv G y)
                     (group_sum (FST(M:B group#(A->B->B)))
                        {X:num->K->bool |
                         (!i. i <= SUC m
                              ==> X i IN {left_coset G g h |g| g IN
                                          group_carrier (G:K group)}) /\
                                          (!i. SUC m < i ==> X i = {})}
                                            (\X. (act:K->B->B)
                                            (group_inv G (@g. g IN X 0))
                                            (f (\i. group_mul G (@g. g IN X i)
                                            (group_mul G
                                            ((\j. if j = 0 then y else s(j - 1))
                                            i) (group_inv G
                                            (@g. g IN X(SUC i))))))))) =
            group_sum (FST(M:B group#(A->B->B)))
              {X:num->K->bool |
               (!i. i <= m ==> X i IN
                    {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
                    (!i. m < i ==> X i = {})}
                      (\X. (act:K->B->B) (group_inv G (@g. g IN X 0))
                             ((\t. group_sum (FST(M:B group#(A->B->B)))
                                     (group_carrier G)
                                       (\g. (act:K->B->B) (group_inv G g)
                                              (f (\j. if j =
                                                0 then g else t(j - 1)))))
                                                (\i. group_mul G (@g. g IN X i)
                                                (group_mul G (s i)
                                                (group_inv G
                                                (@g. g IN X(SUC i)))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fc") ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] FINITE_COSET_TUPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n X i. X IN
    {X:num->K->bool |
     (!i. i <= n ==> X i IN {left_coset G g h |g| g IN group_carrier G}) /\
                                   (!i. n < i ==> X i = {})} /\ i <= n
            ==> (@g:K. g IN X i) IN group_carrier G`
  (LABEL_TAC "rep") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
                 (CONJUNCTS_THEN2 (MP_TAC o SPEC `i:num`) (K ALL_TAC))
                   ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  W(fun (_,gl) ->
     let l = lhs gl in
     let gsh, ylam = dest_comb l in
     let y, body = dest_abs ylam in
     let actp, inner = dest_comb body in
     let gsct, xlam = dest_comb inner in
     let x, b = dest_abs xlam in
     TRANS_TAC EQ_TRANS
       (mk_comb(gsh,
                mk_abs(y, mk_comb(gsct, mk_abs(x, mk_comb(actp, b))))))) THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
   BETA_TAC THEN
  W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand)
     GROUP_MODULE_ACT_GROUP_SUM (lhs gl))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [TATE_TR_MEM_TAC `SUC m`;
      USE_THEN "fc" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      TATE_TR_MEM_TAC `SUC m`];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
   W(fun (_,gl) ->
     let l = lhs gl in
     let gsh, ylam = dest_comb l in
     let y, body = dest_abs ylam in
     let gsct, xlam = dest_comb body in
     let x, b = dest_abs xlam in
     let ph = mk_abs(x, mk_abs(y, b)) in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `G:K group`;
                    `h:K->bool`;
                    `m:num`;
                    `0`; ph]
                   GROUP_SUM_SWAP_COSET_TUPLES_INSERT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0] THEN REPEAT GEN_TAC
                                                   THEN STRIP_TAC THEN
    REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
           [TATE_TR_MEM_TAC `SUC m`; ALL_TAC]) THEN
    USE_THEN "fc" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TATE_TR_MEM_TAC `SUC m`;
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[CONJUNCT1 LT; NOT_SUC; SUC_SUB1] THEN
  W(fun (_,gl) ->
     let rr = rand gl in
     let gsct, xlam = dest_comb rr in
     let x, body = dest_abs xlam in
     let actp, inner = dest_comb body in
     let gsg, glam = dest_comb inner in
     let g, b = dest_abs glam in
     TRANS_TAC EQ_TRANS
       (mk_comb(gsct,
                mk_abs(x, mk_comb(gsg, mk_abs(g, mk_comb(actp, b))))))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN
    DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN
    W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand)
       GROUP_MODULE_ACT_GROUP_SUM (lhs gl))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [TATE_TR_MEM_TAC `m:num`;
        X_GEN_TAC `g:K` THEN DISCH_TAC THEN
        REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
               [TATE_TR_MEM_TAC `m:num`; ALL_TAC]) THEN
        USE_THEN "fc" MATCH_MP_TAC THEN
        REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        TATE_TR_MEM_TAC `m:num`];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]] THEN
  W(fun (_,gl) ->
     let rr = rand gl in
     let gsct, xlam = dest_comb rr in
     let x, body = dest_abs xlam in
     let gsg, glam = dest_comb body in
     let ps = mk_abs(x, glam) in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `G:K group`;
                    `h:K->bool`;
                    `m:num`; ps;
                    `\X:num->K->bool. group_inv G (@g:K. g IN X 0)`]
      GROUP_SUM_COSET_TUPLES_DECOMPOSITION_RIGHT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
      TATE_TR_MEM_TAC `m:num`;
      MAP_EVERY X_GEN_TAC [`X:num->K->bool`; `g:K`] THEN STRIP_TAC THEN
      REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
             [TATE_TR_MEM_TAC `m:num`; ALL_TAC]) THEN
      USE_THEN "fc" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      TATE_TR_MEM_TAC `m:num`];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G /\ (@g:K. g IN Y) IN group_carrier G /\
                (@g:K. g IN X 0) IN group_carrier G` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `Y IN
                   {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE];
      TATE_TR_MEM_TAC `m:num`];
    ALL_TAC] THEN
  W(fun (_,gl) -> let t1 = rand(rand(rand(lhs gl))) and t2 =
    rand(rand(rand(rand gl))) in
     SUBGOAL_THEN (mk_eq(t2, t1)) SUBST1_TAC) THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN BETA_TAC THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
      ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> SUC(i - 1) = i`]];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MODULE_ACT_ACT_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN CONJ_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TATE_TR_MEM_TAC `m:num`;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TATE_TR_MEM_TAC `m:num`;
        TATE_TR_MEM_TAC `m:num`]];
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_LID]]]);;

let GROUP_TATE_FACE_IDENTITY = prove
 (`!G a b c d y:K.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        d IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G b
              (group_mul G (group_mul G (group_inv G y) c) (group_inv G d)) =
            group_mul G (group_inv G
                           (group_mul G a (group_mul G y (group_inv G b))))
                        (group_mul G a (group_mul G c (group_inv G d)))`,
  GROUP_TAC);;

let GROUP_TATE_TRANSFER_FACE = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (f:(num->K)->B) m (s:num->K) i.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!t. t IN group_tuples G (SUC m) ==> f t IN group_carrier(FST M)) /\
        (!t t'. (!j. j < SUC m ==> t j = t' j) ==> f t = f t') /\
        (!j. j < m ==> s j IN h) /\ 1 <= i /\ i <= SUC m
        ==> group_sum (FST M) h
              (\y. group_sum (FST(M:B group#(A->B->B)))
                     {X:num->K->bool |
                      (!i. i <= SUC m
                           ==> X i IN {left_coset G g h |g| g IN
                                       group_carrier (G:K group)}) /\
                                       (!i. SUC m < i ==> X i = {})}
                                         (\X. (act:K->B->B)
                                            (group_inv G (@g. g IN X 0))
                                            (f (\p. group_mul G (@g. g IN X p)
                                            (group_mul G
                                            ((\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then y else if l =
                                            i then group_mul G (group_inv G y)
                                            (s(i - 1)) else s(l - 1)) p)
                                            (group_inv G
                                            (@g. g IN X(SUC p)))))))) =
            group_sum (FST(M:B group#(A->B->B)))
              {X:num->K->bool |
               (!i. i <= m ==> X i IN
                    {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
                    (!i. m < i ==> X i = {})}
                      (\X. (act:K->B->B) (group_inv G (@g. g IN X 0))
                             ((\t. group_sum (FST(M:B group#(A->B->B)))
                                     (group_carrier G)
                                       (\g. f (\l. if l < i -
                                                1 then t l else if l = i -
                                                1 then g else if l =
                                                i then group_mul G
                                                (group_inv G g) (t(i - 1)) else
                                                t(l - 1)))) (\p. group_mul G
                                                (@g. g IN X p)
                                                (group_mul G (s p)
                                                (group_inv G
                                                (@g. g IN X(SUC p)))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fc")
       (CONJUNCTS_THEN2 (LABEL_TAC "fdep") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] FINITE_COSET_TUPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "rep" o
    MATCH_MP GROUP_COSET_TUPLES_REPRESENTATIVE) THEN
  W(fun (_,gl) ->
     let l = lhs gl in
     let gsh, ylam = dest_comb l in
     let y, body = dest_abs ylam in
     let gsct, xlam = dest_comb body in
     let x, b = dest_abs xlam in
     let ph = mk_abs(x, mk_abs(y, b)) in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `G:K group`;
                    `h:K->bool`;
                    `m:num`;
                    `i:num`; ph]
                   GROUP_SUM_SWAP_COSET_TUPLES_INSERT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC
                                               THEN STRIP_TAC THEN
    REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
           [TATE_TR_MEM_TAC `SUC m`; ALL_TAC]) THEN
    USE_THEN "fc" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
    TATE_TR_MEM_TAC `SUC m`;
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  W(fun (_,gl) ->
     let rr = rand gl in
     let gsct, xlam = dest_comb rr in
     let x, body = dest_abs xlam in
     let actp, inner = dest_comb body in
     let gsg, glam = dest_comb inner in
     let g, b = dest_abs glam in
     TRANS_TAC EQ_TRANS
       (mk_comb(gsct,
                mk_abs(x, mk_comb(gsg, mk_abs(g, mk_comb(actp, b))))))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN
    DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN
    W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand)
       GROUP_MODULE_ACT_GROUP_SUM (lhs gl))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [TATE_TR_MEM_TAC `m:num`;
        X_GEN_TAC `g:K` THEN DISCH_TAC THEN
        USE_THEN "fc" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
        REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
        TATE_TR_MEM_TAC `m:num`];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]] THEN
  W(fun (_,gl) ->
     let rr = rand gl in
     let gsct, xlam = dest_comb rr in
     let x, body = dest_abs xlam in
     let gsg, glam = dest_comb body in
     let ps = mk_abs(x, glam) in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `G:K group`;
                    `h:K->bool`;
                    `m:num`; ps;
                    `\X:num->K->bool. (@g:K. g IN X (i - 1))`]
      GROUP_SUM_COSET_TUPLES_DECOMPOSITION_INV)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
      TATE_TR_MEM_TAC `m:num`;
      MAP_EVERY X_GEN_TAC [`X:num->K->bool`; `g:K`] THEN STRIP_TAC THEN
      REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
             [TATE_TR_MEM_TAC `m:num`; ALL_TAC]) THEN
      USE_THEN "fc" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      TATE_TR_MEM_TAC `m:num`];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G /\ (@g:K. g IN Y) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `Y IN
                   {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[LEFT_COSET_REPRESENTATIVE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "fdep" MATCH_MP_TAC THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  ASM_CASES_TAC `l < i - 1` THENL
   [SUBGOAL_THEN `l < i /\ SUC l < i` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `l = i - 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `l:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
      `~(SUC i < i) /\ ~(SUC i = i) /\ SUC i - 1 = i /\ SUC(i - 1) = i /\
                  i - 1 < m /\ i <= m /\ i - 1 <= m` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[LT_REFL] THEN
    ASM_SMT_TAC[GROUP_TATE_FACE_IDENTITY];
    SUBGOAL_THEN `~(l < i) /\ ~(SUC l < i) /\ ~(SUC l = i) /\ SUC l - 1 = l /\
                  SUC(l - 1) = l`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let GROUP_TATE_TRANSFER_SIGNED_SUM = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n (F0:(num->K)->B)
     (z:num->(num->K)->B) l (s:num->K).
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        FINITE l /\
        (!j. j < n ==> s j IN h) /\
        (!t. t IN group_tuples G n
             ==> F0 t = group_sum (FST M) l
                   (\i. (if EVEN i then (\x. x) else group_inv
                           (FST(M:B group#(A->B->B)))) (z i t))) /\
        (!i t. i IN l /\ t IN group_tuples G n
               ==> z i t IN group_carrier(FST M))
        ==> group_sum (FST(M:B group#(A->B->B)))
              {X:num->K->bool |
               (!i. i <= n ==> X i IN
                    {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
                    (!i. n < i ==> X i = {})}
                      (\X. (act:K->B->B) (group_inv G (@g. g IN X 0))
                             (F0 (\p. group_mul G (@g. g IN X p)
                                        (group_mul G (s p)
                                           (group_inv G
                                            (@g. g IN X(SUC p))))))) =
            group_sum (FST M) l
              (\i. (if EVEN i then (\x. x) else group_inv
                      (FST(M:B group#(A->B->B))))
                        (group_sum (FST(M:B group#(A->B->B)))
                           {X:num->K->bool |
                            (!i. i <= n ==> X i IN
                                 {left_coset G g h |g| g IN
                                  group_carrier (G:K group)}) /\
                                  (!i. n < i ==> X i = {})}
                                    (\X. (act:K->B->B)
                                           (group_inv G (@g. g IN X 0))
                                             ((z i) (\p. group_mul G
                                                (@g. g IN X p)
                                                (group_mul G (s p)
                                                (group_inv G
                                                (@g. g IN X(SUC p)))))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] FINITE_COSET_TUPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "rep" o
    MATCH_MP GROUP_COSET_TUPLES_REPRESENTATIVE) THEN
  SUBGOAL_THEN
   `!X. X IN {X:num->K->bool | (!i. i <= n ==> X i IN {left_coset G g h |g| g
    IN group_carrier (G:K group)}) /\ (!i. n < i ==> X i = {})} ==> (\p.
    group_mul G (@g. g IN X p) (group_mul G (s p)
    (group_inv G (@g. g IN X(SUC p))))) IN group_tuples G n`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TATE_TR_MEM_TAC `n:num`;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) {X:num->K->bool | (!i. i <= n ==> X i
    IN {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
    (!i. n < i ==> X i = {})} (\X. (act:K->B->B) (group_inv G (@g. g IN X 0))
    (group_sum (FST M) l (\i. (if EVEN i then (\x. x) else group_inv
    (FST(M:B group#(A->B->B)))) ((z:num->(num->K)->B) i (\p. group_mul G
    (@g. g IN X p) (group_mul G (s p)
    (group_inv G (@g. g IN X(SUC p)))))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `{X:num->K->bool |
      (!i. i <= n ==> X i IN
           {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
           (!i. n < i ==> X i = {})}`;
    `l:num->bool`; `\X:num->K->bool. group_inv G (@g:K. g IN X 0)`;
    `\(X:num->K->bool) (i:num). (z:num->(num->K)->B) i
        (\p. group_mul G (@g. g IN X p)
               (group_mul G (s p) (group_inv G (@g. g IN X(SUC p)))))`]
   GROUP_SUM_ACT_SIGN_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN TATE_TR_MEM_TAC `n:num`;
      ASM_SMT_TAC[]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN REWRITE_TAC[]]);;

let GROUP_TATE_TRANSFER_BOUNDARY = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B)
     (tr:num->((num->K)->B)->(num->K)->B)
    (bdG:num->((num->K)->B)->(num->K)->B)
      (bdH:num->((num->K)->B)->(num->K)->B) m f.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!m (c:(num->K)->B). tr m c =
                             RESTRICTION (group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) m)
                                            (\w. group_sum
                                            (FST(M:B group#(A->B->B)))
                                            {X:num->K->bool |
                                            (!i. i <= m ==> X i IN
                                            {left_coset G g h |g| g IN
                                            group_carrier (G:K group)}) /\
                                            (!i. m < i ==> X i = {})}
                                            (\X. (act:K->B->B)
                                            (group_inv G (@g. g IN X 0))
                                            (c (\i. group_mul G (@g. g IN X i)
                                            (group_mul G (w i)
                                            (group_inv G
                                            (@g. g IN X(SUC i))))))))) /\
        (!m (f:(num->K)->B). bdG m f =
                             RESTRICTION (group_tuples (G:K group) (m - 1))
                               (\s. group_mul (FST(M:B group#(A->B->B)))
                                      (group_sum (FST(M:B group#(A->B->B)))
                                         (group_carrier (G:K group))
                                           (\g. (act:K->B->B)
                                            (group_inv (G:K group) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul (G:K group)
                                            (group_inv (G:K group) k) (s(i - 1))
                                            else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        (!m (f:(num->K)->B). bdH m f =
                             RESTRICTION (group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) (m - 1))
                                            (\s. group_mul
                                            (FST(M:B group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. (act:K->B->B)
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul
                                            (subgroup_generated (G:K group)
                                            (h:K->bool))
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) k)
                                            (s(i - 1)) else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        1 <= m /\ f IN group_carrier(FST(group_cochains G M m))
        ==> tr (m - 1) (bdG m f) = bdH m (tr m f)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; ARITH_RULE `1 <= SUC n`; SUC_SUB1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "tr")
       (CONJUNCTS_THEN2 (LABEL_TAC "bdG") (CONJUNCTS_THEN2 (LABEL_TAC "bdH")
    ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE(h:K->bool)` ASSUME_TAC THENL
  [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASSUME_TAC(GEN `p:num` (MP (ISPECL
   [`G:K group`; `h:K->bool`; `p:num`] FINITE_COSET_TUPLES)
                              (ASSUME `FINITE(group_carrier(G:K group))`))) THEN
  UNDISCH_TAC `(f:(num->K)->B) IN
               group_carrier(FST(group_cochains G
                                   (M:B group#(A->B->B)) (SUC n)))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 (LABEL_TAC "fval") (LABEL_TAC "fdep"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
     (FST(M:B group#(A->B->B))) (group_carrier (G:K group)) (\g. (act:K->B->B)
     (group_inv (G:K group) g) (f (\j. if j = 0 then g else s(j - 1)))) else
     group_sum (FST(M:B group#(A->B->B))) (group_carrier (G:K group)) (\k. f
     (\l. if l < i - 1 then s l else if l = i - 1 then k else if l = i then
     group_mul (G:K group) (group_inv (G:K group) k) (s(i - 1)) else
     s(l - 1)))`;
    `bdG:num->((num->K)->B)->(num->K)->B`; `f:(num->K)->B`; `SUC n`]
   GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(LABEL_TAC "UG" o REWRITE_RULE[SUC_SUB1])] THEN
  SUBGOAL_THEN
    `group_module r (subgroup_generated G h) (M:B group#(A->B->B))
       (act:K->B->B) /\
                FINITE(group_carrier(subgroup_generated G (h:K->bool))) /\
                group_carrier(subgroup_generated G h) = h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
     (FST(M:B group#(A->B->B))) (group_carrier
     (subgroup_generated (G:K group) (h:K->bool))) (\g. (act:K->B->B)
     (group_inv (subgroup_generated (G:K group) (h:K->bool)) g)
     (f (\j. if j = 0 then g else s(j - 1)))) else group_sum
     (FST(M:B group#(A->B->B))) (group_carrier
     (subgroup_generated (G:K group) (h:K->bool))) (\k. f (\l. if l < i - 1
     then s l else if l = i - 1 then k else if l = i then group_mul
     (subgroup_generated (G:K group) (h:K->bool)) (group_inv
     (subgroup_generated (G:K group) (h:K->bool)) k) (s(i - 1)) else
     s(l - 1)))`;
    `bdH:num->((num->K)->B)->(num->K)->B`;
    `(tr:num->((num->K)->B)->(num->K)->B) (SUC n) f`; `SUC n`]
   GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
    REPEAT CONJ_TAC THEN
    REWRITE_TAC[RESTRICTION] THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_SUM];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subgroup_generated (G:K group) (h:K->bool)`; `SUC n`; `t:num->K`;
        `t':num->K`] GROUP_TUPLES_AGREE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[GROUP_SUM_EQ]];
    DISCH_THEN(LABEL_TAC "UH" o REWRITE_RULE[SUC_SUB1])] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
  ASM_CASES_TAC `(s:num->K) IN group_tuples (subgroup_generated G h) n` THENL
   [ALL_TAC;
    USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "bdH" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION; SUC_SUB1]] THEN
  USE_THEN "UH"
    (fun th -> REWRITE_TAC[MATCH_MP th
                             (ASSUME `(s:num->K) IN group_tuples
                                      (subgroup_generated G h) n`)]) THEN
  USE_THEN "tr" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
  REWRITE_TAC[RESTRICTION; ASSUME
                `(s:num->K) IN group_tuples (subgroup_generated G h) n`] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `n:num`; `(bdG:num->((num->K)->B)->(num->K)->B) (SUC n) f`;
    `\(i:num) (t:num->K). if i =
     0 then group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g. (act:K->B->B) (group_inv G g)
              ((f:(num->K)->B) (\j. if j = 0 then g else t(j - 1)))) else
                group_sum (FST M) (group_carrier G)
                  (\k. f (\l. if l < i - 1 then t l else if l = i -
                              1 then k else if l = i then group_mul G
                                (group_inv G k) (t(i - 1)) else t(l - 1)))`;
    `0..SUC n`; `s:num->K`] GROUP_TATE_TRANSFER_SIGNED_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; IN_GROUP_TUPLES; GROUP_SUM];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SUBGROUP_GENERATED;
              ASSUME `group_carrier(subgroup_generated G (h:K->bool)) = h`] THEN
  ASM_CASES_TAC `i = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `f:(num->K)->B`; `n:num`; `s:num->K`]
     GROUP_TATE_TRANSFER_FACE_0) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_TUPLES];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    AP_TERM_TAC THEN USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[RESTRICTION; IN_GROUP_TUPLES];
    REWRITE_TAC[ASSUME `~(i = 0)`] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `f:(num->K)->B`; `n:num`; `s:num->K`; `i:num`]
     GROUP_TATE_TRANSFER_FACE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_TUPLES];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[IN_GROUP_TUPLES;
                ASSUME `group_carrier(subgroup_generated G (h:K->bool)) = h`] THEN
    ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_GROUP_TUPLES]]);;


(* ------------------------------------------------------------------------- *)
(* Corestriction in degrees k >= 0 and the coboundary.                       *)
(* ------------------------------------------------------------------------- *)

(* In degree n corestriction sends a cochain c of h to t |-> sum over the    *)
(* left cosets X of r((t_0..t_(n-1)) X) c(i |-> group_transfer_element G (t  *)
(* i) ((t_(i+1)..t_(n-1)) X)). The transfer elements form a tuple in h and   *)
(* the translated cosets are cosets (GROUP_TATE_TRANSFER_TUPLE); the first   *)
(* face, the merged faces and the last face of the formula are the formula   *)
(* at the faces (GROUP_TATE_CORESTRICTION_FIRST, _MERGE, _LAST, _TERM), so   *)
(* corestriction commutes with the coboundary                                *)
(* (GROUP_TATE_CORESTRICTION_COBOUNDARY).                                    *)

let GROUP_TATE_TRANSFER_TUPLE = prove
 (`!G h n (t:num->K) X.
        h subgroup_of G /\ t IN group_tuples G n /\
        X IN {left_coset G g h |g| g IN group_carrier G}
        ==> (!i. i <= n
                 ==> left_coset G
                       (group_tuple_product G (n - i) (\j. t(i + j))) X IN
                     {left_coset G g h |g| g IN group_carrier G}) /\
            (\i. group_transfer_element G (t i)
                  (left_coset G
                     (group_tuple_product G (n - SUC i) (\j. t(SUC i + j))) X))
            IN group_tuples (subgroup_generated G h) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= n
                    ==> group_tuple_product G (n - i) (\j. (t:num->K)(i + j)) IN
                        group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_TUPLE_PRODUCT THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
    REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT];
    REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `(t:num->K) i`;
      `left_coset G
         (group_tuple_product G (n - SUC i) (\j. (t:num->K)(SUC i + j))) X`]
     GROUP_TRANSFER_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
        ASM_SIMP_TAC[group_tuples; IN_ELIM_THM];
        ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT]];
      SIMP_TAC[]]]);;

let GROUP_TATE_CORESTRICTION_FIRST = prove
 (`!G h n (t:num->K) X.
        h subgroup_of G /\ t IN group_tuples G (SUC n) /\
        X IN {left_coset G g h |g| g IN group_carrier G}
        ==> group_mul G
              (@g. g IN left_coset G (group_tuple_product G (SUC n) t) X)
             (group_transfer_element G (t 0)
               (left_coset G
                  (group_tuple_product G (SUC n - SUC 0)
                     (\j. t(SUC 0 + j))) X)) =
            group_mul G (t 0)
              (@g. g IN left_coset G (group_tuple_product G n (t o SUC)) X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `group_tuple_product G (SUC n - SUC 0) (\j. (t:num->K)(SUC 0 + j)) =
                group_tuple_product G n (t o SUC)` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `SUC n - SUC 0 = n`] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC n)` THEN
  REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_tuple_product G n ((t:num->K) o SUC) IN group_carrier G`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_TUPLE_PRODUCT; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_TUPLE_PRODUCT_SUC_LEFT] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `(t:num->K) 0`;
                 `group_tuple_product G n ((t:num->K) o SUC)`; `X:K->bool`]
                GROUP_TRANSFER_ELEMENT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT]);;

let GROUP_TATE_CORESTRICTION_MERGE = prove
 (`!G h n k (t:num->K) X i.
        h subgroup_of G /\ t IN group_tuples G (SUC n) /\
        X IN {left_coset G g h |g| g IN group_carrier G} /\ k < n /\ i < n
        ==> group_tuple_merge (subgroup_generated G h) k
             (\i. group_transfer_element G (t i)
                   (left_coset G
                      (group_tuple_product G (SUC n - SUC i) (\j. t(SUC i + j)))
                        X)) i =
            group_transfer_element G (group_tuple_merge G k t i)
             (left_coset G
                (group_tuple_product G (n - SUC i)
                   (\j. group_tuple_merge G k t (SUC i + j))) X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC n)` THEN
  REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
  REWRITE_TAC[group_tuple_merge; SUBGROUP_GENERATED] THEN
  ASM_CASES_TAC `i:num < k` THEN ASM_REWRITE_TAC[] THENL
  [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(\j. if SUC i + j < k then (t:num->K)(SUC i + j)
                       else if SUC i + j = k then group_mul G (t k) (t(SUC k))
                       else t(SUC(SUC i + j))) =
                  group_tuple_merge G (k - SUC i) (\j. t(SUC i + j))` SUBST1_TAC THENL
     [REWRITE_TAC[group_tuple_merge; FUN_EQ_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_TUPLE_PRODUCT_MERGE];
   (SUBGOAL_THEN `(\j. if SUC i + j < k then (t:num->K)(SUC i + j)
                     else if SUC i + j = k then group_mul G (t k) (t(SUC k))
                     else t(SUC(SUC i + j))) =
                (\j. t(SUC(SUC i) + j))` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `i:num = k` THEN ASM_REWRITE_TAC[]) THENL
   [(FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
      `group_tuple_product G (n - SUC k) (\j. (t:num->K)(SUC(SUC k) + j)) IN
                  group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_TUPLE_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `group_tuple_product G (SUC n - SUC k) (\j. (t:num->K)(SUC k + j)) =
                  group_mul G (t(SUC k))
                   (group_tuple_product G (n - SUC k) (\j. t(SUC(SUC k) + j)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `SUC n - SUC k = SUC(n - SUC k)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) GROUP_TUPLE_PRODUCT_SUC_LEFT o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ADD_CLAUSES] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[o_THM];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `SUC n - SUC(SUC k) = n - SUC k`]) THEN
    ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT; GROUP_TRANSFER_ELEMENT_MUL];
    REWRITE_TAC[ARITH_RULE `SUC n - SUC(SUC i) = n - SUC i`]]]);;

let GROUP_TATE_CORESTRICTION_LAST = prove
 (`!G h n (t:num->K) X.
        h subgroup_of G /\ t IN group_tuples G (SUC n) /\
        X IN {left_coset G g h |g| g IN group_carrier G}
        ==> left_coset G (group_tuple_product G (SUC n) t) X =
            left_coset G (group_tuple_product G n t) (left_coset G (t n) X) /\
            !i. i < n
                ==> group_transfer_element G (t i)
                     (left_coset G
                        (group_tuple_product G (SUC n - SUC i)
                           (\j. t(SUC i + j))) X) =
                    group_transfer_element G (t i)
                     (left_coset G
                        (group_tuple_product G (n - SUC i) (\j. t(SUC i + j)))
                       (left_coset G (t n) X))`,
  ASM_SMT_TAC[IN_GROUP_TUPLES; group_tuple_product; GROUP_TRANSFER_ELEMENT_MUL;
    GROUP_TUPLE_PRODUCT]);;

let GROUP_TATE_CORESTRICTION_TERM = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n (c:(num->K)->B) (t:num->K) k.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!s t. (!i. i < n ==> s i = t i) ==> c s = c t) /\
        t IN group_tuples G (SUC n) /\ k <= n
        ==> group_sum (FST M)
              {left_coset G g h |g| g IN group_carrier (G:K group)}
             (\X. act (@g. g IN
                           left_coset G
                             (group_tuple_product G (n)
                                (group_tuple_merge G k (t:num->K))) X)
                                  ((c:(num->K)->B)
                                     (\i. group_transfer_element G
                                            ((group_tuple_merge G k (t:num->K)) i)
                                              (left_coset G
                                                 (group_tuple_product G
                                                 (n - SUC i) (\j.
                                                 (group_tuple_merge G k (t:num->K))
                                                 (SUC i + j))) X)))) =
            group_sum (FST M)
              {left_coset G g h |g| g IN group_carrier (G:K group)}
             (\X. act (@g. g IN
                           left_coset G
                             (group_tuple_product G (SUC n) (t:num->K)) X)
                               ((c:(num->K)->B)
                                  (group_tuple_merge
                                     (subgroup_generated G (h:K->bool)) k
                                       (\i. group_transfer_element G
                                              ((t:num->K) i)
                                                (left_coset G
                                                 (group_tuple_product G
                                                 (SUC n - SUC i)
                                                 (\j. (t:num->K)
                                                 (SUC i + j))) X)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cdep") STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC n)` THEN
  REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
  ASM_CASES_TAC `k:num < n` THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[GROUP_TUPLE_PRODUCT_MERGE];
      REMOVE_THEN "cdep" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_TATE_CORESTRICTION_MERGE;
        IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `k:num = n` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `group_sum (FST(M:B group#(A->B->B))) {left_coset G g h |g| g IN group_carrier
    (G:K group)} (\Y. act (@g. g IN left_coset G (group_tuple_product G (n) (t:num->K)) Y)
    ((c:(num->K)->B) (\i. group_transfer_element G ((t:num->K) i) (left_coset G (group_tuple_product
    G (n - SUC i) (\j. (t:num->K) (SUC i + j))) Y))))` THEN
                                      CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN
      ASM_SMT_TAC[GROUP_TUPLE_PRODUCT_AGREE; group_tuple_merge];
      REMOVE_THEN "cdep" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[group_tuple_merge] THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN
      ASM_SMT_TAC[GROUP_TUPLE_PRODUCT_AGREE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `h:K->bool`; `(t:num->K) n`] LEFT_COSETS_LEFT_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LT]; STRIP_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
                  [SYM th]) THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) GROUP_SUM_IMAGE (lhand gl))) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(SPEC_ALL GROUP_TATE_CORESTRICTION_LAST) THEN
  ASM_REWRITE_TAC[IN_GROUP_TUPLES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REMOVE_THEN "cdep" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th2 ->
    SIMP_TAC[group_tuple_merge; th1; th2])));;

let GROUP_TATE_CORESTRICTION_COBOUNDARY = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B)
    (cor:num->((num->K)->B)->(num->K)->B) n c.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!n (c:(num->K)->B).
           cor n c =
           RESTRICTION (group_tuples G n)
            (\t. group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                  (\X. act (@g. g IN left_coset G (group_tuple_product G n t) X)
                           (c (\i. group_transfer_element G (t i)
                                    (left_coset G
                                      (group_tuple_product G (n - SUC i)
                                        (\j. t(SUC i + j))) X)))))) /\
        c IN group_carrier(FST(group_cochains (subgroup_generated G h) M n))
        ==> group_coboundary G M act n (cor n c) =
            cor (SUC n) (group_coboundary (subgroup_generated G h) M act n c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cor") MP_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS; IN_GROUP_TUPLES] THEN
  FIRST_ASSUM(fun th ->
                REWRITE_TAC[MATCH_MP
                              CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 (LABEL_TAC "cval") (LABEL_TAC "cdep"))) THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE];
    ALL_TAC] THEN
  USE_THEN "cor" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "cor" (K ALL_TAC) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `t:num->K` THEN
  ASM_CASES_TAC `(t:num->K) IN group_tuples G (SUC n)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[group_coboundary; RESTRICTION]] THEN
  MP_TAC(ISPECL
   [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
   GROUP_COBOUNDARY_APPLY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `(t:num->K) o SUC IN group_tuples G n /\
                (!k. group_tuple_merge G k t IN group_tuples G n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES; IN_GROUP_TUPLES; o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
    `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
     ==> (@g. g IN
              left_coset G (group_tuple_product G (n) ((t:num->K) o SUC)) X) IN
              group_carrier G /\
              (c:(num->K)->B)
                (\i. group_transfer_element G (((t:num->K) o SUC) i)
                       (left_coset G
                          (group_tuple_product G (n - SUC i)
                             (\j. ((t:num->K) o SUC) (SUC i + j))) X)) IN
                             group_carrier(FST(M:B group#(A->B->B))) /\
                             (@g. g IN left_coset G
                                    (group_tuple_product G (SUC n) (t:num->K))
                                      X) IN group_carrier G /\
                                      (!k. (c:(num->K)->B)
                                      (group_tuple_merge
                                      (subgroup_generated G (h:K->bool)) k
                                      (\i. group_transfer_element G
                                      ((t:num->K) i)
                                      (left_coset G
                                      (group_tuple_product G (SUC n - SUC i)
                                      (\j. (t:num->K) (SUC i + j))) X))) IN
                                      group_carrier(FST M))`
                                      (LABEL_TAC "xfacts") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `SUC n`; `t:num->K`; `X:K->bool`]
     GROUP_TATE_TRANSFER_TUPLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_TUPLE_MERGE_IN_GROUP_TUPLES) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_TUPLES]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                                 (ASSUME `(h:K->bool) subgroup_of G`)]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT; GROUP_TUPLE_PRODUCT];
      REMOVE_THEN "cval" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i` o
                    check (fun th -> can (find_term ((=) `SUC n - SUC i`))
                             (concl th) &&
        not (can (find_term ((=) `group_tuple_merge:(K)group->num->(num->K)->num->K`))
               (concl th)))) THEN
      ASM_REWRITE_TAC[LT_SUC; ARITH_RULE `SUC n - SUC(SUC i) = n - SUC i`; ADD_CLAUSES];
      ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT; GROUP_TUPLE_PRODUCT];
      GEN_TAC THEN REMOVE_THEN "cval" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
     ==> act (@g. g IN
                  left_coset G (group_tuple_product G (SUC n) (t:num->K)) X)
                    (group_coboundary (subgroup_generated G (h:K->bool))
                       (M:B group#(A->B->B)) (act:K->B->B) n (c:(num->K)->B)
                         (\i. group_transfer_element G ((t:num->K) i)
                                (left_coset G
                                   (group_tuple_product G (SUC n - SUC i)
                                      (\j. (t:num->K) (SUC i + j))) X))) =
                                      group_mul (FST M)
                                      (act ((t:num->K) 0)
                                      (act (@g. g IN
                                      left_coset G
                                      (group_tuple_product G (n) (t o SUC)) X)
                                      (c (\i. group_transfer_element G
                                      ((t o SUC) i)
                                      (left_coset G
                                      (group_tuple_product G (n - SUC i)
                                      (\j. (t o SUC) (SUC i + j))) X)))))
                                      (group_sum (FST M) (0..n)
                                      (\k. if EVEN k then group_inv (FST M)
                                      (act (@g. g IN
                                      left_coset G
                                      (group_tuple_product G (SUC n) (t:num->K))
                                      X) (c (group_tuple_merge
                                      (subgroup_generated G (h:K->bool)) k
                                      (\i. group_transfer_element G
                                      ((t:num->K) i)
                                      (left_coset G
                                      (group_tuple_product G (SUC n - SUC i)
                                      (\j. (t:num->K) (SUC i + j))) X))))) else
                                      act (@g. g IN
                                      left_coset G
                                      (group_tuple_product G (SUC n) (t:num->K))
                                      X) (c (group_tuple_merge
                                      (subgroup_generated G (h:K->bool)) k
                                      (\i. group_transfer_element G
                                      ((t:num->K) i)
                                      (left_coset G
                                      (group_tuple_product G (SUC n - SUC i)
                                      (\j. (t:num->K) (SUC i + j))) X))))))`
                                      (LABEL_TAC "summand") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    USE_THEN "xfacts" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `SUC n`; `t:num->K`; `X:K->bool`]
     GROUP_TATE_TRANSFER_TUPLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY] THEN
    REMOVE_THEN "cdep" (K ALL_TAC) THEN
    SUBGOAL_THEN
      `(\i. group_transfer_element G ((t:num->K) i) (left_coset G
       (group_tuple_product G (SUC n - SUC i) (\j. (t:num->K) (SUC i + j))) X))
       o SUC = (\i. group_transfer_element G (((t:num->K) o SUC) i) (left_coset
       G (group_tuple_product G (n - SUC i)
       (\j. ((t:num->K) o SUC) (SUC i + j))) X))`
                                   SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[ARITH_RULE `SUC n - SUC(SUC i) = n - SUC i`; ADD_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL GROUP_TATE_CORESTRICTION_FIRST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_TUPLES]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                                 (ASSUME `(h:K->bool) subgroup_of G`)]) THEN
    SUBGOAL_THEN
      `group_transfer_element G ((t:num->K) 0)
         (left_coset G
            (group_tuple_product G (SUC n - SUC 0) (\j. t (SUC 0 + j))) X) IN
            group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `(act:K->B->B)
         (@g. g IN left_coset G (group_tuple_product G (SUC n) (t:num->K)) X)
           (act (group_transfer_element G ((t:num->K) 0)
                   (left_coset G
                      (group_tuple_product G (SUC n - SUC 0)
                         (\j. t (SUC 0 + j))) X))
                           ((c:(num->K)->B)
                              (\i. group_transfer_element G
                                     (((t:num->K) o SUC) i)
                                       (left_coset G
                                        (group_tuple_product G (n - SUC i)
                                        (\j. ((t:num->K) o SUC) (SUC i + j)))
                                        X)))) = act ((t:num->K) 0)
                                        (act (@g. g IN
                                        left_coset G
                                        (group_tuple_product G (n)
                                        ((t:num->K) o SUC)) X)
                                        ((c:(num->K)->B)
                                        (\i. group_transfer_element G
                                        (((t:num->K) o SUC) i)
                                        (left_coset G
                                        (group_tuple_product G (n - SUC i)
                                        (\j. ((t:num->K) o SUC) (SUC i + j)))
                                        X))))` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN AP_TERM_TAC THEN
    W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand)
      GROUP_MODULE_ACT_GROUP_SUM (lhs gl))) THEN
    ASM_SMT_TAC[FINITE_NUMSEG; GROUP_INV; GROUP_SUM_EQ];
    ALL_TAC] THEN
  USE_THEN "summand"
    (fun th -> GEN_REWRITE_TAC RAND_CONV [MATCH_MP GROUP_SUM_EQ th]) THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL (rand gl))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_SUM] THEN ASM_SMT_TAC[IN_GROUP_TUPLES];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand)
      GROUP_MODULE_ACT_GROUP_SUM (lhs gl))) THEN
    ASM_SMT_TAC[IN_GROUP_TUPLES];
    W(fun (_,gl) ->
        MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP (rand gl))) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_NUMSEG; GROUP_INV];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL GROUP_TATE_CORESTRICTION_TERM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[ABELIAN_GROUP_SUM_INV; FINITE_RESTRICT]]);;


(* ------------------------------------------------------------------------- *)
(* Restriction of cochains, the splice at degree -1 and extension by zero.   *)
(* ------------------------------------------------------------------------- *)

(* Restricting a cochain to the tuples in h commutes with the coboundary     *)
(* (GROUP_TATE_RESTRICTION_COBOUNDARY). At the splice from degree -1 to 0,   *)
(* the restriction of the norm of x is the norm over h of the transfer of x  *)
(* (GROUP_TATE_RESTRICTION_NORM), and the corestriction of the norm over h   *)
(* of c is the norm over G of c extended by zero                             *)
(* (GROUP_TATE_CORESTRICTION_NORM). In degrees k <= -2 corestriction extends *)
(* a chain of h by zero: a tuple with an inserted entry is a tuple in h      *)
(* exactly when the entry and the old tuple are                              *)
(* (GROUP_TUPLES_SUBGROUP_FACE_0, _FACE), so the faces of the extension are  *)
(* the extended faces over h (GROUP_TATE_EXTENSION_FACE) and extension       *)
(* commutes with the boundary (GROUP_TATE_EXTENSION_BOUNDARY).               *)

let GROUP_TATE_RESTRICTION_COBOUNDARY = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n c.
        group_module r G M act /\
        c IN group_carrier(FST(group_cochains G M n))
        ==> RESTRICTION (group_tuples (subgroup_generated G h) (SUC n))
              (group_coboundary G M act n c) =
            group_coboundary (subgroup_generated G h) M act n
              (RESTRICTION (group_tuples (subgroup_generated G h) n) c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `\x:K. x`; `\x:B. x`; `n:num`; `c:(num->K)->B`]
   GROUP_COBOUNDARY_COMPATIBLE_COCHAIN_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
    MODULE_HOMOMORPHISM_ID; group_compatible_cochain_map; o_DEF; ETA_AX]);;

let GROUP_TATE_RESTRICTION_NORM = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (x:(num->K)->B).
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        x IN group_carrier(FST(group_cochains G M 0))
        ==> RESTRICTION
              (group_tuples (subgroup_generated (G:K group) (h:K->bool)) 0)
             (RESTRICTION (group_tuples G 0)
                (\t. group_module_norm G M act (x t))) =
            RESTRICTION (group_tuples
                           (subgroup_generated (G:K group) (h:K->bool)) 0)
             (\t. group_module_norm
                    (subgroup_generated (G:K group) (h:K->bool)) M act
                   (RESTRICTION
                      (group_tuples (subgroup_generated (G:K group) (h:K->bool))
                         0) (\w. group_sum (FST(M:B group#(A->B->B)))
                                   {X:num->K->bool |
                                    (!i. i <= 0 ==> X i IN
                                         {left_coset G g h |g| g IN
                                          group_carrier (G:K group)}) /\
                                          (!i. 0 < i ==> X i = {})}
                                            (\X. (act:K->B->B)
                                                   (group_inv G (@g. g IN X 0))
                                                     (x (\i. group_mul G
                                                       (@g. g IN X i)
                                                       (group_mul G (w i)
                                                       (group_inv G
                                                 (@g. g IN X(SUC i)))))))) t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `(x:(num->K)->B) IN
               group_carrier(FST(group_cochains G
                                   (M:B group#(A->B->B)) 0))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS; GROUP_TUPLES_0; IN_UNIV; CONJUNCT1 LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[RESTRICTION_UNIV] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `t:num->K` THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_COSET_TUPLES_0] THEN
  SUBGOAL_THEN `!s. (x:(num->K)->B) s = x t`
    (fun th -> ONCE_REWRITE_TAC[]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!Y. Y IN {left_coset G g h |g| g IN group_carrier (G:K group)}
                ==> (@g:K. g IN Y) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SMT_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) h`; `M:B group#(A->B->B)`;
    `act:K->B->B`] GROUP_MODULE_NORM) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  W(fun (_,gl) -> let rr = rand gl in
     MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                    rator rr; rand(rator(rand rr)); rand(rand rr)]
                      GROUP_SUM_MODULE_HOMOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[group_module_norm; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `G:K group`; `h:K->bool`;
    `\g:K. (act:K->B->B) g ((x:(num->K)->B) t)`; `group_id(G:K group)`]
   GROUP_SUM_LEFT_COSET_DECOMPOSITION_INV) THEN
  ASM_SIMP_TAC[GROUP_ID] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `group_inv G (@g:K. g IN Y) IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_MUL_LID]);;

let GROUP_TATE_CORESTRICTION_NORM = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (c:(num->K)->B).
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        c IN group_carrier(FST(group_cochains
                                 (subgroup_generated (G:K group)
                                    (h:K->bool)) M 0))
        ==> RESTRICTION (group_tuples G 0)
             (\t. group_sum (FST M)
                    {left_coset G g h |g| g IN group_carrier (G:K group)}
                   (\X. act (@g. g IN
                                 left_coset G (group_tuple_product G 0 t) X)
                          (RESTRICTION
                             (group_tuples
                                (subgroup_generated (G:K group) (h:K->bool)) 0)
                            (\t. group_module_norm
                                   (subgroup_generated (G:K group) (h:K->bool))
                                     M act (c t))
                            (\i. group_transfer_element G (t i)
                                   (left_coset G
                                      (group_tuple_product G (0 - SUC i)
                                         (\j. t(SUC i + j))) X))))) =
            RESTRICTION (group_tuples G 0)
             (\t. group_module_norm G M act
                   (RESTRICTION (group_tuples G 0)
                     (\t. if t IN
                          group_tuples
                            (subgroup_generated (G:K group) (h:K->bool)) 0 then
                              c t else group_id(FST M)) t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `(c:(num->K)->B) IN
               group_carrier(FST(group_cochains
                                   (subgroup_generated (G:K group) (h:K->bool))
                                     (M:B group#(A->B->B)) 0))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS; GROUP_TUPLES_0; IN_UNIV; CONJUNCT1 LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[RESTRICTION_UNIV; group_tuple_product] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `t:num->K` THEN BETA_TAC THEN
  SUBGOAL_THEN `!s. (c:(num->K)->B) s = c t`
    (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
     ==> (@g:K. g IN X) IN group_carrier G /\ left_coset G (group_id G) X = X`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LEFT_COSET_REPRESENTATIVE; LEFT_COSET_ID; LEFT_COSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_module_norm; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `G:K group`; `h:K->bool`;
    `\g:K. (act:K->B->B) g ((c:(num->K)->B) t)`]
   GROUP_SUM_LEFT_COSET_DECOMPOSITION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:K->bool`) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand)
     GROUP_MODULE_ACT_GROUP_SUM (lhs gl))) THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; FINITE_SUBSET]);;

let GROUP_TUPLES_SUBGROUP_FACE_0 = prove
 (`!G h n (s:num->K) k.
        h subgroup_of G
        ==> ((\j. if j = 0 then k else s(j - 1)) IN
             group_tuples (subgroup_generated G h) (SUC n) <=>
             k IN h /\ s IN group_tuples (subgroup_generated G h) n)`,
  ASM_SMT_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP; LT_SUC; SUC_SUB1]);;

let GROUP_TUPLES_SUBGROUP_FACE = prove
 (`!G h n (s:num->K) k i.
        h subgroup_of G /\ s IN group_tuples G n /\ k IN group_carrier G /\
        1 <= i /\ i <= SUC n
        ==> ((\l. if l < i - 1 then s l
                  else if l = i - 1 then k
                  else if l = i then group_mul G (group_inv G k) (s(i - 1))
                  else s(l - 1)) IN
             group_tuples (subgroup_generated G h) (SUC n) <=>
             k IN h /\ s IN group_tuples (subgroup_generated G h) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(s:num->K) IN group_tuples G n` THEN
  ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(k:K) IN h` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `j < i - 1` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
      ASM_SIMP_TAC[ARITH_RULE `j < n ==> j < SUC n`];
      ALL_TAC] THEN
    ASM_CASES_TAC `j = i - 1` THENL
     [ASM_SMT_TAC[GROUP_MUL_RINV_CANCEL; IN_SUBGROUP_MUL];
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC j`) THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]);;

let GROUP_TATE_EXTENSION_FACE = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n (c:(num->K)->B) i (s:num->K).
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!t. t IN group_tuples (subgroup_generated (G:K group) (h:K->bool))
               (SUC n) ==> c t IN group_carrier(FST M)) /\
        i <= SUC n /\ s IN group_tuples G n
        ==> (if i = 0 then group_sum (FST(M:B group#(A->B->B)))
               (group_carrier (G:K group))
                 (\g. (act:K->B->B) (group_inv (G:K group) g)
                        ((RESTRICTION (group_tuples G (SUC n))
                            (\t. if t IN
                                 group_tuples
                                   (subgroup_generated (G:K group) (h:K->bool))
                                     (SUC n) then (c:(num->K)->B) t else
                                       group_id(FST(M:B group#(A->B->B)))))
                                         (\j. if j = 0 then g else s(j - 1))))
                                           else group_sum
                                            (FST(M:B group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\k. (RESTRICTION
                                            (group_tuples G (SUC n))
                                            (\t. if t IN
                                            group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) (SUC n) then
                                            (c:(num->K)->B) t else
                                            group_id(FST(M:B group#(A->B->B)))))
                                            (\l. if l < i - 1 then s l else if l
                                            = i - 1 then k else if l =
                                            i then group_mul (G:K group)
                                            (group_inv (G:K group) k) (s(i - 1))
                                            else s(l - 1)))) =
            (if s IN group_tuples (subgroup_generated (G:K group) (h:K->bool)) n
               then (if i =
                     0 then group_sum (FST(M:B group#(A->B->B)))
                       (group_carrier
                          (subgroup_generated (G:K group) (h:K->bool)))
                            (\g. (act:K->B->B)
                                   (group_inv (subgroup_generated (G:K group)
                                                (h:K->bool)) g)
                                                (c (\j. if j =
                                                0 then g else s(j - 1)))) else
                                                group_sum (FST(M:B
                                                group#(A->B->B)))
                                                (group_carrier
                                                (subgroup_generated (G:K group)
                                                (h:K->bool)))
                                                (\k. c (\l. if l < i -
                                                1 then s l else if l = i -
                                                1 then k else if l =
                                                i then group_mul
                                                (subgroup_generated (G:K group)
                                                (h:K->bool))
                                                (group_inv (subgroup_generated
                                                (G:K group) (h:K->bool)) k)
                                                (s(i - 1)) else s(l - 1)))) else
                                                group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASSUME_TAC(REWRITE_RULE[IN_GROUP_TUPLES]
               (ASSUME `(s:num->K) IN group_tuples G n`)) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G /\ ~(g IN h)
                ==> g IN group_carrier G` (K ALL_TAC) THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g. if (g:K) IN h /\
            s IN group_tuples (subgroup_generated (G:K group) (h:K->bool)) n
            then (act:K->B->B) (group_inv G g)
              ((c:(num->K)->B) (\j. if j = 0 then g else s(j - 1)))
            else group_id(FST M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_TUPLES_SUBGROUP_FACE_0; IN_GROUP_TUPLES] THEN
      ASM_SMT_TAC[GROUP_INV];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[GROUP_SUM_ID] THEN
    REWRITE_TAC[GSYM GROUP_SUM_RESTRICT_SET] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B))) (group_carrier G) (\k. if (k:K) IN h
      /\ s IN group_tuples (subgroup_generated (G:K group) (h:K->bool)) n then
      (c:(num->K)->B) (\l. if l < i - 1 then s l else if l = i - 1 then k else
      if l = i then group_mul G (group_inv G k) (s(i - 1)) else s(l - 1)) else
      group_id(FST M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(\l. if l < i - 1 then (s:num->K) l else if l = i - 1 then k
                         else if l = i then group_mul G (group_inv G k)
                           (s(i - 1)) else s(l - 1))
                    IN group_tuples G (SUC n)` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_GROUP_TUPLES; GROUP_MUL; GROUP_INV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(SPEC_ALL GROUP_TUPLES_SUBGROUP_FACE) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[GROUP_SUM_ID] THEN
    REWRITE_TAC[GSYM GROUP_SUM_RESTRICT_SET] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN ASM SET_TAC[]]);;

let GROUP_TATE_EXTENSION_BOUNDARY = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B)
    (bdG:num->((num->K)->B)->(num->K)->B)
      (bdH:num->((num->K)->B)->(num->K)->B) m c.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G) /\
        (!m (f:(num->K)->B). bdG m f =
                             RESTRICTION (group_tuples (G:K group) (m - 1))
                               (\s. group_mul (FST(M:B group#(A->B->B)))
                                      (group_sum (FST(M:B group#(A->B->B)))
                                         (group_carrier (G:K group))
                                           (\g. (act:K->B->B)
                                            (group_inv (G:K group) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul (G:K group)
                                            (group_inv (G:K group) k) (s(i - 1))
                                            else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        (!m (f:(num->K)->B). bdH m f =
                             RESTRICTION (group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) (m - 1))
                                            (\s. group_mul
                                            (FST(M:B group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. (act:K->B->B)
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul
                                            (subgroup_generated (G:K group)
                                            (h:K->bool))
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) k)
                                            (s(i - 1)) else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        1 <= m /\ c IN
        group_carrier(FST(group_cochains
                            (subgroup_generated (G:K group) (h:K->bool)) M m))
        ==> RESTRICTION (group_tuples G (m - 1))
             (\t. if t IN
                  group_tuples (subgroup_generated (G:K group) (h:K->bool))
                    (m - 1) then bdH m c t else group_id(FST M)) =
            bdG m (RESTRICTION (group_tuples G m)
                     (\t. if t IN
                          group_tuples
                            (subgroup_generated (G:K group) (h:K->bool)) m then
                              (c:(num->K)->B) t else
                                group_id(FST(M:B group#(A->B->B)))))`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; ARITH_RULE `1 <= SUC n`; SUC_SUB1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bdG")
       (CONJUNCTS_THEN2 (LABEL_TAC "bdH") ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `(c:(num->K)->B) IN
               group_carrier(FST(group_cochains
                                   (subgroup_generated (G:K group) (h:K->bool))
                                     (M:B group#(A->B->B)) (SUC n)))` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 (LABEL_TAC "cval") (LABEL_TAC "cdep"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
     (FST(M:B group#(A->B->B))) (group_carrier
     (subgroup_generated (G:K group) (h:K->bool))) (\g. (act:K->B->B)
     (group_inv (subgroup_generated (G:K group) (h:K->bool)) g)
     (f (\j. if j = 0 then g else s(j - 1)))) else group_sum
     (FST(M:B group#(A->B->B))) (group_carrier
     (subgroup_generated (G:K group) (h:K->bool))) (\k. f (\l. if l < i - 1
     then s l else if l = i - 1 then k else if l = i then group_mul
     (subgroup_generated (G:K group) (h:K->bool)) (group_inv
     (subgroup_generated (G:K group) (h:K->bool)) k) (s(i - 1)) else
     s(l - 1)))`;
    `bdH:num->((num->K)->B)->(num->K)->B`; `c:(num->K)->B`; `SUC n`]
   GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      FINITE_SUBSET];
    DISCH_THEN(LABEL_TAC "UH" o REWRITE_RULE[SUC_SUB1])] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\i (f:(num->K)->B) (s:num->K). if i = 0 then group_sum
     (FST(M:B group#(A->B->B))) (group_carrier (G:K group)) (\g. (act:K->B->B)
     (group_inv (G:K group) g) (f (\j. if j = 0 then g else s(j - 1)))) else
     group_sum (FST(M:B group#(A->B->B))) (group_carrier (G:K group)) (\k. f
     (\l. if l < i - 1 then s l else if l = i - 1 then k else if l = i then
     group_mul (G:K group) (group_inv (G:K group) k) (s(i - 1)) else
     s(l - 1)))`;
    `bdG:num->((num->K)->B)->(num->K)->B`;
    `(RESTRICTION (group_tuples G (SUC n))
        (\t. if t IN
             group_tuples (subgroup_generated (G:K group) (h:K->bool)) (SUC n)
               then (c:(num->K)->B) t else
                 group_id(FST(M:B group#(A->B->B)))))`;
    `SUC n`] GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(REWRITE_TAC[] THEN NO_TAC) THEN
    TRY ARITH_TAC THENL
     [ASM_SMT_TAC[RESTRICTION; GROUP_ID];
      REPEAT GEN_TAC
                          THEN ASM_SMT_TAC[RESTRICTION; GROUP_TUPLES_AGREE]];
    DISCH_THEN(LABEL_TAC "UG" o REWRITE_RULE[SUC_SUB1])] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
  ASM_CASES_TAC `(s:num->K) IN group_tuples G n` THENL
   [ALL_TAC;
    USE_THEN "bdG" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION; SUC_SUB1]] THEN
  USE_THEN "UG"
    (fun th -> REWRITE_TAC[MATCH_MP th
                             (ASSUME `(s:num->K) IN group_tuples G n`)]) THEN
  GEN_REWRITE_TAC LAND_CONV [RESTRICTION] THEN
  REWRITE_TAC[ASSUME `(s:num->K) IN group_tuples G n`] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (0..SUC n) (\i. (if EVEN i then
    (\x. x) else group_inv (FST M)) (if s IN group_tuples
    (subgroup_generated (G:K group) (h:K->bool)) n then (\i (f:(num->K)->B)
    (s:num->K). if i = 0 then group_sum (FST(M:B group#(A->B->B)))
    (group_carrier (subgroup_generated (G:K group) (h:K->bool))) (\g.
    (act:K->B->B) (group_inv (subgroup_generated (G:K group) (h:K->bool)) g)
    (f (\j. if j = 0 then g else s(j - 1)))) else group_sum
    (FST(M:B group#(A->B->B))) (group_carrier
    (subgroup_generated (G:K group) (h:K->bool))) (\k. f (\l. if l < i - 1 then
    s l else if l = i - 1 then k else if l = i then group_mul
    (subgroup_generated (G:K group) (h:K->bool)) (group_inv
    (subgroup_generated (G:K group) (h:K->bool)) k) (s(i - 1)) else s(l - 1))))
    i c s else group_id(FST M)))` THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [USE_THEN "UH"
        (fun th -> REWRITE_TAC[MATCH_MP th
                                 (ASSUME `(s:num->K) IN
                                         group_tuples
                                         (subgroup_generated (G:K group)
                                         (h:K->bool)) n`)]);
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
      ASM_SMT_TAC[GROUP_INV_ID]];
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC_ALL GROUP_TATE_EXTENSION_FACE) THEN
    ASM_SMT_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Linearity of the cochain maps.                                            *)
(* ------------------------------------------------------------------------- *)

(* A map of cochains that is additive and r-linear at each tuple is a module *)
(* homomorphism (MODULE_HOMOMORPHISM_GROUP_COCHAINS_POINTWISE); so are the   *)
(* transfer (MODULE_HOMOMORPHISM_GROUP_TATE_TRANSFER), restriction of        *)
(* cochains (_RESTRICTION_COCHAIN), extension by zero (_EXTENSION) and the   *)
(* corestriction formula (_CORESTRICTION_COCHAIN).                           *)

let MODULE_HOMOMORPHISM_GROUP_COCHAINS_POINTWISE = prove
 (`!r (G1:K group) (G2:L group) (M:B group#(A->B->B)) n m u.
        module r M /\
        (!c. c IN group_carrier(FST(group_cochains G1 M n))
             ==> u c IN group_carrier(FST(group_cochains G2 M m))) /\
        (!c1 c2 w. c1 IN group_carrier(FST(group_cochains G1 M n)) /\
                   c2 IN group_carrier(FST(group_cochains G1 M n)) /\
                   w IN group_tuples G2 m
                   ==> u (RESTRICTION (group_tuples G1 n)
                           (\t. group_mul (FST M) (c1 t) (c2 t))) w =
                       group_mul (FST M) (u c1 w) (u c2 w)) /\
        (!a c w. a IN ring_carrier r /\
                 c IN group_carrier(FST(group_cochains G1 M n)) /\
                 w IN group_tuples G2 m
                 ==> u (RESTRICTION (group_tuples G1 n) (\t. SND M a (c t))) w =
                     SND M a (u c w))
        ==> module_homomorphism r
              (group_cochains G1 M n,group_cochains G2 M m) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "into")
    (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "smul")))) THEN
  MP_TAC(ISPECL
   [`G1:K group`; `M:B group#(A->B->B)`; `n:num`] GROUP_COCHAINS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "mul1") (LABEL_TAC "smul1"))))) THEN
  MP_TAC(ISPECL
   [`G2:L group`; `M:B group#(A->B->B)`; `m:num`] GROUP_COCHAINS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car2")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "mul2") (LABEL_TAC "smul2"))))) THEN
  SUBGOAL_THEN
    `!f w. f IN group_carrier(FST(group_cochains (G2:L group)
                                    (M:B group#(A->B->B)) m)) /\
                      ~(w IN group_tuples G2 m) ==> f w = ARB`
                        (LABEL_TAC "ext") THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; IN_EXTENSIONAL]; ALL_TAC] THEN
  REMOVE_THEN "car2" (K ALL_TAC) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "into" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`c1:(num->K)->B`; `c2:(num->K)->B`]
                        THEN STRIP_TAC THEN
    SUBGOAL_THEN
      `group_mul (FST(group_cochains (G1:K group) (M:B group#(A->B->B)) n))
         c1 c2 IN
                  group_carrier(FST(group_cochains G1 M n))` MP_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
      USE_THEN "mul1" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC] THEN
    USE_THEN "mul2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `c:(num->K)->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
      `SND(group_cochains (G1:K group) (M:B group#(A->B->B)) n) (a:A) c IN
                  group_carrier(FST(group_cochains G1 M n))` MP_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL_GEN; MODULE_GROUP_COCHAINS];
      USE_THEN "smul1" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC] THEN
    USE_THEN "smul2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION]]);;

let MODULE_HOMOMORPHISM_GROUP_TATE_TRANSFER = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) m.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G)
        ==> module_homomorphism r
             (group_cochains G M m,group_cochains (subgroup_generated G h) M m)
             (\c. RESTRICTION (group_tuples (subgroup_generated G h) m)
                   (\w. group_sum (FST(M:B group#(A->B->B)))
                          {X:num->K->bool |
                           (!i. i <= m ==> X i IN
                                {left_coset G g h |g| g IN
                                 group_carrier (G:K group)}) /\
                                 (!i. m < i ==> X i = {})}
                                   (\X. (act:K->B->B)
                                          (group_inv G (@g. g IN X 0))
                                            (c (\p. group_mul G (@g. g IN X p)
                                                      (group_mul G (w p)
                                                       (group_inv G
                                                    (@g. g IN X(SUC p)))))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] FINITE_COSET_TUPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "rep" o
    MATCH_MP GROUP_COSET_TUPLES_REPRESENTATIVE) THEN
  SUBGOAL_THEN
    `!X (w:num->K). X IN
     {X:num->K->bool |
      (!i. i <= m ==> X i IN
           {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
           (!i. m < i ==> X i = {})} /\ (!i. i < m ==> w i IN h)
                ==> (\p. group_mul G (@g. g IN X p)
                           (group_mul G (w p)
                              (group_inv G (@g. g IN X(SUC p))))) IN
                              group_tuples G m` (LABEL_TAC "tup") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN TATE_TR_MEM_TAC `m:num`;
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COCHAINS_POINTWISE THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `!w. w IN group_tuples (subgroup_generated (G:K group) (h:K->bool)) m
     <=> (!i. i < m ==> (w:num->K) i IN h)`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cdep"))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    ASM_SMT_TAC[RESTRICTION; GROUP_SUM];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (G:K group) (h:K->bool)`; `m:num`; `s:num->K`;
      `t:num->K`] GROUP_TUPLES_AGREE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN
    DISCH_TAC THEN BETA_TAC THEN
    AP_TERM_TAC THEN USE_THEN "cdep" MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[]];
    REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (CONJUNCTS_THEN2 (K ALL_TAC)
                  (CONJUNCTS_THEN2 (LABEL_TAC "c1v") (K ALL_TAC)))
    (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (K ALL_TAC)
          (CONJUNCTS_THEN2 (LABEL_TAC "c2v") (K ALL_TAC))) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL (rand gl))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN X_GEN_TAC `X:num->K->bool` THEN
    DISCH_TAC THEN
    USE_THEN "tup" (MP_TAC o SPECL [`X:num->K->bool`; `w:num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    TRY(TATE_TR_MEM_TAC `m:num`) THEN
    TRY(USE_THEN "c1v" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "c2v" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "tup" (MP_TAC o SPECL [`X:num->K->bool`; `w:num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(TATE_TR_MEM_TAC `m:num`) THEN
  TRY(USE_THEN "c1v" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "c2v" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cv") (K ALL_TAC)))
      ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  W(fun (_,gl) -> let rr = rand(rand gl) in
     MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                    `SND(M:B group#(A->B->B)) a`; rand(rator rr); rand rr]
                      GROUP_SUM_MODULE_HOMOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN
    X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
    USE_THEN "tup" (MP_TAC o SPECL [`X:num->K->bool`; `w:num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [TATE_TR_MEM_TAC `m:num`; USE_THEN "cv" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "tup" (MP_TAC o SPECL [`X:num->K->bool`; `w:num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(TATE_TR_MEM_TAC `m:num`) THEN
  USE_THEN "cv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let MODULE_HOMOMORPHISM_GROUP_TATE_RESTRICTION_COCHAIN = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act /\ h subgroup_of G
        ==> module_homomorphism r
             (group_cochains G M n,group_cochains (subgroup_generated G h) M n)
             (RESTRICTION (group_tuples (subgroup_generated G h) n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!w. w IN group_tuples (subgroup_generated G h) n
                ==> (w:num->K) IN group_tuples G n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COCHAINS_POINTWISE THEN
  ASM_REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      ASM_SMT_TAC[RESTRICTION; GROUP_TUPLES_AGREE]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_HOMOMORPHISM_GROUP_TATE_EXTENSION = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) m.
        group_module r G M act /\ h subgroup_of G
        ==> module_homomorphism r
             (group_cochains (subgroup_generated G h) M m,group_cochains G M m)
             (\c. RESTRICTION (group_tuples G m)
                   (\t. if t IN group_tuples (subgroup_generated G h) m then c t
                        else group_id(FST M)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COCHAINS_POINTWISE THEN
  ASM_REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION; GROUP_ID];
      REPEAT GEN_TAC THEN ASM_SMT_TAC[RESTRICTION;
        GROUP_TUPLES_AGREE]];
    ASM_SMT_TAC[RESTRICTION; GROUP_MUL_LID; GROUP_ID];
    ASM_SMT_TAC[RESTRICTION; MODULE_SMUL_ID]]);;

let MODULE_HOMOMORPHISM_GROUP_TATE_CORESTRICTION_COCHAIN = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act /\ h subgroup_of G /\ FINITE(group_carrier G)
        ==> module_homomorphism r
             (group_cochains (subgroup_generated G h) M n,group_cochains G M n)
             (\c. RESTRICTION (group_tuples G n)
                   (\t. group_sum (FST(M:B group#(A->B->B)))
                          {left_coset G g h |g| g IN group_carrier (G:K group)}
                            (\X. (act:K->B->B)
                                   (@g:K. g IN left_coset G
                                            (group_tuple_product G n t) X)
                                              (c (\i. group_transfer_element G
                                                       (t i) (left_coset G
                                                       (group_tuple_product G
                                                       (n - SUC i) (\j.
                                                       t(SUC i + j))) X))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t X. t IN group_tuples G n /\ X IN {left_coset G g h |g| g IN
    group_carrier (G:K group)} ==> (\i. group_transfer_element G ((t:num->K) i)
    (left_coset G (group_tuple_product G (n - SUC i)
    (\j. (t:num->K)(SUC i + j))) X)) IN group_tuples (subgroup_generated G h) n
    /\ (@g:K. g IN left_coset G (group_tuple_product G n (t:num->K)) X) IN
    group_carrier G`
  (LABEL_TAC "facts") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_TATE_TRANSFER_TUPLE];
      ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT; GROUP_TUPLE_PRODUCT; IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COCHAINS_POINTWISE THEN
  ASM_REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                 (CONJUNCTS_THEN2 (LABEL_TAC "cv") (LABEL_TAC "cdep"))) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_SMT_TAC[RESTRICTION; GROUP_SUM];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(SPEC_ALL GROUP_TUPLES_AGREE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      BETA_TAC THEN
      BINOP_TAC THENL
       [AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN
        MATCH_MP_TAC GROUP_TUPLE_PRODUCT_AGREE THEN ASM_REWRITE_TAC[];
        USE_THEN "cdep" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        BETA_TAC THEN
        BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC GROUP_TUPLE_PRODUCT_AGREE THEN
        ASM_SMT_TAC[]]];
    MAP_EVERY X_GEN_TAC [`c1:(num->K)->B`; `c2:(num->K)->B`; `t:num->K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
                 (CONJUNCTS_THEN2 (K ALL_TAC)
                    (CONJUNCTS_THEN2 (LABEL_TAC "c1v") (K ALL_TAC)))
      (CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 (K ALL_TAC)
            (CONJUNCTS_THEN2 (LABEL_TAC "c2v") (K ALL_TAC))) ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    W(fun (_,gl) ->
        MP_TAC(PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL (rand gl))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ];
    MAP_EVERY X_GEN_TAC [`a:A`; `c:(num->K)->B`; `t:num->K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (K ALL_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "cv") (K ALL_TAC))) ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    W(fun (_,gl) -> let rr = rand(rand gl) in
       MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                      `SND(M:B group#(A->B->B)) a`; rand(rator rr); rand rr]
                        GROUP_SUM_MODULE_HOMOMORPHISM)) THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; GROUP_SUM_EQ]]);;


(* ------------------------------------------------------------------------- *)
(* Restriction and corestriction on Hhat^k.                                  *)
(* ------------------------------------------------------------------------- *)

(* The degree cases combine: the restriction and corestriction maps of       *)
(* cochains in every degree are r-linear and commute with the Tate           *)
(* differentials of G and h (GROUP_TATE_RESTRICTION_CHAIN_MAP,               *)
(* GROUP_TATE_CORESTRICTION_CHAIN_MAP). By MODULE_COMPLEX_COHOMOLOGY_MAP,    *)
(* group_tate_cohomology_restriction G h M act k is an r-linear map          *)
(* Hhat^k(G,M) -> Hhat^k(h,M) and group_tate_cohomology_corestriction one    *)
(* back, each sending a representative's image into the image class          *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION, GROUP_TATE_COHOMOLOGY_CORESTRICTION). *)
(* A representative of a class is a cochain of the class's degree            *)
(* (GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN).                                    *)

let GROUP_TATE_RESTRICTION_CHAIN_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B)
     (bdG:num->((num->K)->B)->(num->K)->B)
    (bdH:num->((num->K)->B)->(num->K)->B) (deg:int->num)
      (DG:int->((num->K)->B)->(num->K)->B)
    (DH:int->((num->K)->B)->(num->K)->B) (RES:int->((num->K)->B)->(num->K)->B).
        group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
        h subgroup_of G /\
        FINITE(group_carrier G) /\
        (!m (f:(num->K)->B). bdG m f =
                             RESTRICTION (group_tuples (G:K group) (m - 1))
                               (\s. group_mul (FST(M:B group#(A->B->B)))
                                      (group_sum (FST(M:B group#(A->B->B)))
                                         (group_carrier (G:K group))
                                           (\g. (act:K->B->B)
                                            (group_inv (G:K group) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul (G:K group)
                                            (group_inv (G:K group) k) (s(i - 1))
                                            else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        (!m (f:(num->K)->B). bdH m f =
                             RESTRICTION (group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) (m - 1))
                                            (\s. group_mul
                                            (FST(M:B group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. (act:K->B->B)
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul
                                            (subgroup_generated (G:K group)
                                            (h:K->bool))
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) k)
                                            (s(i - 1)) else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        (!j. deg j = if &0 <= j then num_of_int j else num_of_int(--j - &1)) /\
        (!j (f:(num->K)->B). DG j f = if &0 <=
                             j then group_coboundary (G:K group)
                               (M:B group#(A->B->B)) (act:K->B->B)
                                 (num_of_int j) f else if j =
                                 --(&1) then RESTRICTION
                                   (group_tuples (G:K group) 0)
                                     (\t. group_module_norm (G:K group) M act
                                            (f t)) else bdG
                                            (num_of_int(--j - &1)) f) /\
        (!j (f:(num->K)->B). DH j f = if &0 <=
                             j then group_coboundary
                               (subgroup_generated (G:K group) (h:K->bool))
                                 (M:B group#(A->B->B)) (act:K->B->B)
                                   (num_of_int j) f else if j =
                                   --(&1) then RESTRICTION
                                     (group_tuples
                                        (subgroup_generated (G:K group)
                                           (h:K->bool)) 0)
                                            (\t. group_module_norm
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) M act (f t)) else bdH
                                            (num_of_int(--j - &1)) f) /\
        (!j (c:(num->K)->B). RES j c = if &0 <=
                             j then RESTRICTION
                               (group_tuples
                                  (subgroup_generated (G:K group) (h:K->bool))
                                    (num_of_int j)) c else let m =
                                    num_of_int(--j - &1) in RESTRICTION
                                      (group_tuples
                                         (subgroup_generated (G:K group)
                                            (h:K->bool)) m)
                                            (\w. group_sum
                                            (FST(M:B group#(A->B->B)))
                                            {X:num->K->bool |
                                            (!i. i <= m ==> X i IN
                                            {left_coset G g h |g| g IN
                                            group_carrier (G:K group)}) /\
                                            (!i. m < i ==> X i = {})}
                                            (\X. (act:K->B->B)
                                            (group_inv G (@g. g IN X 0))
                                            (c (\i. group_mul G (@g. g IN X i)
                                            (group_mul G (w i)
                                            (group_inv G
                                            (@g. g IN X(SUC i)))))))))
        ==> (!j. module_homomorphism r
                  (group_cochains G M (deg j),
                   group_cochains (subgroup_generated (G:K group) (h:K->bool)) M
                     (deg j)) (RES j)) /\
            (!j x. x IN group_carrier(FST(group_cochains G M (deg j)))
                   ==> RES (j + &1) (DG j x) = DH j (RES j x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bdG") (CONJUNCTS_THEN2 (LABEL_TAC "bdH")
    (CONJUNCTS_THEN2 (LABEL_TAC "deg") (CONJUNCTS_THEN2 (LABEL_TAC "DG")
    (CONJUNCTS_THEN2 (LABEL_TAC "DH") (LABEL_TAC "RES"))))))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:int` THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    USE_THEN "RES" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THENL
     [ASM_SIMP_TAC[ETA_AX; MODULE_HOMOMORPHISM_GROUP_TATE_RESTRICTION_COCHAIN];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_TATE_TRANSFER THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `j:int` THEN
  REPEAT_TCL DISJ_CASES_THEN
    (fun th -> try (X_CHOOSE_THEN `n:num` SUBST1_TAC th) with _ ->
       SUBST1_TAC th)
    (SPEC `j:int` GROUP_TATE_INT_CASES) THEN
  X_GEN_TAC `x:(num->K)->B` THEN USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["DG"; "DH"; "RES"] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THENL
  [ASM_SMT_TAC[GROUP_TATE_RESTRICTION_COBOUNDARY];
   ASM_SMT_TAC[GROUP_TATE_RESTRICTION_COBOUNDARY];
   ASM_SIMP_TAC[INT_ARITH `-- &1 + &1:int = &0`; INT_ARITH `~(&0:int <= -- &1)`;
     INT_ARITH `--(-- &1) - &1:int = &0`; INT_POS; NUM_OF_INT_OF_NUM; GROUP_TATE_RESTRICTION_NORM];
   REWRITE_TAC[GROUP_TATE_INT_FACTS; NUM_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\m (c:(num->K)->B). RESTRICTION (group_tuples
     (subgroup_generated (G:K group) (h:K->bool)) m) (\w. group_sum
     (FST(M:B group#(A->B->B))) {X:num->K->bool | (!i. i <= m ==> X i IN
     {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
     (!i. m < i ==> X i = {})} (\X. (act:K->B->B) (group_inv G (@g. g IN X 0))
     (c (\i. group_mul G (@g. g IN X i) (group_mul G (w i)
     (group_inv G (@g. g IN X(SUC i))))))))`;
    `bdG:num->((num->K)->B)->(num->K)->B`;
    `bdH:num->((num->K)->B)->(num->K)->B`; `n + 1`; `x:(num->K)->B`]
   GROUP_TATE_TRANSFER_BOUNDARY) THEN
  REWRITE_TAC[ADD_SUB; ARITH_RULE `1 <= n + 1`] THEN
  ASM_SMT_TAC[]]);;

let GROUP_TATE_CORESTRICTION_CHAIN_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B)
     (bdG:num->((num->K)->B)->(num->K)->B)
    (bdH:num->((num->K)->B)->(num->K)->B) (deg:int->num)
      (DG:int->((num->K)->B)->(num->K)->B)
    (DH:int->((num->K)->B)->(num->K)->B) (COR:int->((num->K)->B)->(num->K)->B).
        group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
        h subgroup_of G /\
        FINITE(group_carrier G) /\
        (!m (f:(num->K)->B). bdG m f =
                             RESTRICTION (group_tuples (G:K group) (m - 1))
                               (\s. group_mul (FST(M:B group#(A->B->B)))
                                      (group_sum (FST(M:B group#(A->B->B)))
                                         (group_carrier (G:K group))
                                           (\g. (act:K->B->B)
                                            (group_inv (G:K group) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul (G:K group)
                                            (group_inv (G:K group) k) (s(i - 1))
                                            else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier (G:K group))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        (!m (f:(num->K)->B). bdH m f =
                             RESTRICTION (group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) (m - 1))
                                            (\s. group_mul
                                            (FST(M:B group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. (act:K->B->B)
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) g)
                                            (f (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(M:B
                                            group#(A->B->B)))
                                            (group_sum (FST(M:B
                                            group#(A->B->B))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\k. f (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul
                                            (subgroup_generated (G:K group)
                                            (h:K->bool))
                                            (group_inv (subgroup_generated
                                            (G:K group) (h:K->bool)) k)
                                            (s(i - 1)) else s(l - 1))))))
                                            ((if EVEN m then (\x. x) else
                                            group_inv (FST(M:B
                                            group#(A->B->B))))
                                            (group_sum (FST(M:B
                                            group#(A->B->B)))
                                            (group_carrier
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)))
                                            (\g. f (\l. if l < m - 1 then s
                                            l else g))))))) /\
        (!j. deg j = if &0 <= j then num_of_int j else num_of_int(--j - &1)) /\
        (!j (f:(num->K)->B). DG j f = if &0 <=
                             j then group_coboundary (G:K group)
                               (M:B group#(A->B->B)) (act:K->B->B)
                                 (num_of_int j) f else if j =
                                 --(&1) then RESTRICTION
                                   (group_tuples (G:K group) 0)
                                     (\t. group_module_norm (G:K group) M act
                                            (f t)) else bdG
                                            (num_of_int(--j - &1)) f) /\
        (!j (f:(num->K)->B). DH j f = if &0 <=
                             j then group_coboundary
                               (subgroup_generated (G:K group) (h:K->bool))
                                 (M:B group#(A->B->B)) (act:K->B->B)
                                   (num_of_int j) f else if j =
                                   --(&1) then RESTRICTION
                                     (group_tuples
                                        (subgroup_generated (G:K group)
                                           (h:K->bool)) 0)
                                            (\t. group_module_norm
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) M act (f t)) else bdH
                                            (num_of_int(--j - &1)) f) /\
        (!j (c:(num->K)->B). COR j c = if &0 <= j then let n =
                             num_of_int j in RESTRICTION (group_tuples G n)
                               (\t. group_sum (FST(M:B group#(A->B->B)))
                                      {left_coset G g h |g| g IN
                                       group_carrier (G:K group)}
                                         (\X. (act:K->B->B)
                                            (@g. g IN left_coset G
                                            (group_tuple_product G n t) X)
                                            (c (\i. group_transfer_element G
                                            (t i) (left_coset G
                                            (group_tuple_product G (n - SUC i)
                                            (\j. t(SUC i + j))) X))))) else let
                                            m = num_of_int(--j - &1) in
                                            RESTRICTION (group_tuples G m)
                                            (\t. if t IN
                                            group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) m then c t else
                                            group_id(FST M)))
        ==> (!j. module_homomorphism r
                  (group_cochains (subgroup_generated (G:K group) (h:K->bool)) M
                     (deg j),group_cochains G M (deg j)) (COR j)) /\
            (!j x. x IN group_carrier(FST(group_cochains
                                            (subgroup_generated (G:K group)
                                               (h:K->bool)) M (deg j)))
                   ==> COR (j + &1) (DH j x) = DG j (COR j x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bdG") (CONJUNCTS_THEN2 (LABEL_TAC "bdH")
    (CONJUNCTS_THEN2 (LABEL_TAC "deg") (CONJUNCTS_THEN2 (LABEL_TAC "DG")
    (CONJUNCTS_THEN2 (LABEL_TAC "DH") (LABEL_TAC "COR"))))))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:int` THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    USE_THEN "COR" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF;
      MODULE_HOMOMORPHISM_GROUP_TATE_CORESTRICTION_COCHAIN;
      MODULE_HOMOMORPHISM_GROUP_TATE_EXTENSION];
    ALL_TAC] THEN
  X_GEN_TAC `j:int` THEN
  REPEAT_TCL DISJ_CASES_THEN
    (fun th -> try (X_CHOOSE_THEN `n:num` SUBST1_TAC th) with _ ->
       SUBST1_TAC th)
    (SPEC `j:int` GROUP_TATE_INT_CASES) THEN
  X_GEN_TAC `x:(num->K)->B` THEN USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["DG"; "DH"; "COR"] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THENL
  [REWRITE_TAC[INT_OF_NUM_ADD; INT_POS; NUM_OF_INT_OF_NUM; GSYM ADD1] THEN
   DISCH_TAC THEN
   MP_TAC(TATE_INSTANCE []
    [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
     `act:K->B->B`; `SUC n`; `x:(num->K)->B`]
    GROUP_TATE_CORESTRICTION_COBOUNDARY) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM(BETA_RULE th)])];
   REWRITE_TAC[INT_ADD_LID; INT_POS; NUM_OF_INT_OF_NUM; ONE] THEN DISCH_TAC THEN
   MP_TAC(TATE_INSTANCE []
    [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
     `act:K->B->B`; `0`; `x:(num->K)->B`]
    GROUP_TATE_CORESTRICTION_COBOUNDARY) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM(BETA_RULE th)])];
   ASM_SIMP_TAC[INT_ARITH `-- &1 + &1:int = &0`; INT_ARITH `~(&0:int <= -- &1)`;
     INT_ARITH `--(-- &1) - &1:int = &0`; INT_POS; NUM_OF_INT_OF_NUM;
     GROUP_TATE_CORESTRICTION_NORM];
   REWRITE_TAC[GROUP_TATE_INT_FACTS; NUM_OF_INT_OF_NUM] THEN DISCH_TAC THEN
   MP_TAC(ISPECL
    [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
     `act:K->B->B`; `bdG:num->((num->K)->B)->(num->K)->B`;
     `bdH:num->((num->K)->B)->(num->K)->B`; `n + 1`; `x:(num->K)->B`]
    GROUP_TATE_EXTENSION_BOUNDARY) THEN
   REWRITE_TAC[ADD_SUB; ARITH_RULE `1 <= n + 1`] THEN
   ASM_SMT_TAC[]]);;

let GROUP_TATE_COHOMOLOGY_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G
        ==> module_homomorphism r
             (group_tate_cohomology G M act k,
              group_tate_cohomology (subgroup_generated G h) M act k)
             (group_tate_cohomology_restriction G h M act k) /\
            !x c. x IN group_carrier(FST(group_tate_cohomology G M act k)) /\
                  c IN x
                  ==> (if &0 <= k
                       then RESTRICTION
                             (group_tuples (subgroup_generated G h)
                                           (num_of_int k)) c
                       else let m = num_of_int(--k - &1) in
                            RESTRICTION
                             (group_tuples (subgroup_generated G h) m)
                             (\w. group_sum (FST M)
                                   {X | (!i. i <= m
                                             ==> X i IN
                                                 {left_coset G g h |g|
                                                  g IN group_carrier G}) /\
                                        (!i. m < i ==> X i = {})}
                                   (\X. act (group_inv G (@g. g IN X 0))
                                         (c (\i. group_mul G (@g. g IN X i)
                                                  (group_mul G (w i)
                                                   (group_inv G
                                                    (@g. g IN X(SUC i)))))))))
                      IN group_tate_cohomology_restriction G h M act k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated (G:K group) (h:K->bool)) (M:B
     group#(A->B->B)) (act:K->B->B) /\
    FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL)
   [[`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`];
    [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
     `M:B group#(A->B->B)`; `act:K->B->B`]] THEN
  TATE_FACT_TAC GROUP_TATE_RESTRICTION_CHAIN_MAP
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
    `act:K->B->B`] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:int. group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. group_tate_cohomology (G:K group) (M:B group#(A->B->B))
       (act:K->B->B) j`;
    `\j:int. group_cochains (subgroup_generated (G:K group) (h:K->bool))
       (M:B group#(A->B->B))
         (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) (subgroup_generated G h)`;
    `\j:int. group_tate_cohomology (subgroup_generated (G:K group) (h:K->bool))
       (M:B group#(A->B->B)) (act:K->B->B) j`;
    `(RES:K group->(K->bool)->int->((num->K)->B)->(num->K)->B) G h`; `k:int`]
   MODULE_COMPLEX_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; GROUP_MODULE_IMP_MODULE] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    BETA_TAC THEN STRIP_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    ASM_SIMP_TAC[group_tate_cohomology_restriction];
    ASM_SIMP_TAC[group_tate_cohomology_restriction]]);;

let GROUP_TATE_COHOMOLOGY_CORESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G
        ==> module_homomorphism r
             (group_tate_cohomology (subgroup_generated G h) M act k,
              group_tate_cohomology G M act k)
             (group_tate_cohomology_corestriction G h M act k) /\
            !x c. x IN group_carrier(FST(group_tate_cohomology
                                           (subgroup_generated G h) M act k)) /\
                  c IN x
                  ==> (if &0 <= k
                       then let n = num_of_int k in
                            RESTRICTION (group_tuples G n)
                             (\t. group_sum (FST M)
                                   {left_coset G g h |g| g IN group_carrier G}
                                   (\X. act (@g. g IN
                                              left_coset G
                                               (group_tuple_product G n t) X)
                                         (c (\i. group_transfer_element G (t i)
                                                  (left_coset G
                                                    (group_tuple_product G
                                                      (n - SUC i)
                                                      (\j. t(SUC i + j))) X)))))
                       else let m = num_of_int(--k - &1) in
                            RESTRICTION (group_tuples G m)
                             (\t. if t IN
                                     group_tuples (subgroup_generated G h) m
                                  then c t else group_id(FST M)))
                      IN group_tate_cohomology_corestriction G h M act k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated (G:K group) (h:K->bool)) (M:B
     group#(A->B->B)) (act:K->B->B) /\
    FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL)
   [[`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`];
    [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
     `M:B group#(A->B->B)`; `act:K->B->B`]] THEN
  TATE_FACT_TAC GROUP_TATE_CORESTRICTION_CHAIN_MAP
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
    `act:K->B->B`] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:int. group_cochains (subgroup_generated (G:K group) (h:K->bool))
       (M:B group#(A->B->B))
         (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) (subgroup_generated G h)`;
    `\j:int. group_tate_cohomology (subgroup_generated (G:K group) (h:K->bool))
       (M:B group#(A->B->B)) (act:K->B->B) j`;
    `\j:int. group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. group_tate_cohomology (G:K group) (M:B group#(A->B->B))
       (act:K->B->B) j`;
    `(COR:K group->(K->bool)->int->((num->K)->B)->(num->K)->B) G h`; `k:int`]
   MODULE_COMPLEX_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; GROUP_MODULE_IMP_MODULE] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    BETA_TAC THEN STRIP_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    REWRITE_TAC[group_tate_cohomology_corestriction] THEN TATE_FOLD_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_tate_cohomology_corestriction] THEN TATE_FOLD_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) k x c.
        group_module r G M act /\ FINITE(group_carrier G) /\
        x IN group_carrier(FST(group_tate_cohomology G M act k)) /\ c IN x
        ==> c IN group_carrier(FST(group_cochains G M
                   (if &0 <= k then num_of_int k else num_of_int(--k - &1))))`,
  REPEAT STRIP_TAC THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:int. group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. group_tate_cohomology (G:K group) (M:B group#(A->B->B))
       (act:K->B->B) j`;
    `k:int`] MODULE_COMPLEX_CLASS) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; GROUP_MODULE_IMP_MODULE] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    ASM_SMT_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The bridges in degree 0.                                                  *)
(* ------------------------------------------------------------------------- *)

(* In degree 0 restriction is the restriction of the 0-cochain               *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION_ZERO) and corestriction is             *)
(* Algebra's group_module_relative_norm                                      *)
(* (GROUP_TATE_COHOMOLOGY_CORESTRICTION_ZERO). These are the bridges of the  *)
(* maps.                                                                     *)

let GROUP_TATE_COHOMOLOGY_RESTRICTION_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h x c.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        x IN group_carrier(FST(group_tate_cohomology G M act (&0))) /\ c IN x
        ==> group_tate_cohomology_restriction G h M act (&0) x IN
            group_carrier(FST(group_tate_cohomology (subgroup_generated G h)
                                                    M act (&0))) /\
            RESTRICTION (group_tuples (subgroup_generated G h) 0) c IN
            group_tate_cohomology_restriction G h M act (&0) x`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`;
    `&0:int`] GROUP_TATE_COHOMOLOGY_RESTRICTION) THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]);;

let GROUP_TATE_COHOMOLOGY_CORESTRICTION_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h x c.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        x IN group_carrier(FST(group_tate_cohomology (subgroup_generated G h)
                                                     M act (&0))) /\
        c IN x
        ==> group_tate_cohomology_corestriction G h M act (&0) x IN
            group_carrier(FST(group_tate_cohomology G M act (&0))) /\
            RESTRICTION (group_tuples G 0)
             (\t. group_module_relative_norm G h M act (c t)) IN
            group_tate_cohomology_corestriction G h M act (&0) x`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`;
    `&0:int`] GROUP_TATE_COHOMOLOGY_CORESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
    (MP_TAC o SPECL [`x:((num->K)->B)->bool`; `c:(num->K)->B`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
                check (fun th -> try
                         fst(dest_const(fst(strip_comb(rand(concl th))))) =
                         "group_tate_cohomology_corestriction" with Failure _
                           -> false)) THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `&0:int`; `x:((num->K)->B)->bool`;
    `c:(num->K)->B`] GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_SUBSET;
     SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS; GROUP_TUPLES_0; IN_UNIV; CONJUNCT1 LT] THEN STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_UNIV; group_module_relative_norm; group_tuple_product; FUN_EQ_THM] THEN
  X_GEN_TAC `t:num->K` THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[FORALL_IN_GSPEC; LEFT_COSET_ID; LEFT_COSET;
    SUBGROUP_OF_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing on coinduced modules.                                           *)
(* ------------------------------------------------------------------------- *)

(* A complex whose cocycles of degree k are coboundaries has trivial         *)
(* cohomology in degree k (MODULE_COMPLEX_TRIVIAL_COHOMOLOGY).               *)
(* For the coinduced module I = group_coinduced G {1} M (\g x. x), the map   *)
(* delta a = (1 |-> a, else 0) is a homomorphism M -> I                      *)
(* (GROUP_HOMOMORPHISM_COINDUCED_DELTA) and every m in I is the sum over g   *)
(* of g^-1 delta(m g) (GROUP_COINDUCED_DELTA_SUM, with                       *)
(* GROUP_SUM_GROUP_DELTA, GROUP_SUM_DELTA and the pointwise evaluation of    *)
(* sums GROUP_COINDUCED_GROUP_SUM_EVAL). The Tate complex of I is exact: in  *)
(* degree 0 a cocycle is a norm (GROUP_TATE_COINDUCED_EXACT_ZERO); in degree *)
(* -1 a 0-chain of norm 0 is a boundary                                      *)
(* (GROUP_TATE_COINDUCED_EXACT_MINUS_ONE); in degrees k <= -2 the chains     *)
(* sigma c t = delta(c (t o SUC) (t 0)) form a contracting homotopy, the     *)
(* faces of sigma c being delta of the faces of c                            *)
(* (GROUP_TATE_COINDUCED_HOMOTOPY_FACE), so that bd(sigma c) = c for every   *)
(* cycle c (GROUP_TATE_COINDUCED_EXACT_NEGATIVE). Hence Hhat^k(G,I) = 0 for  *)
(* every k (GROUP_TATE_COHOMOLOGY_COINDUCED; k >= 1 by                       *)
(* GROUP_TATE_COHOMOLOGY_POSITIVE and Algebra's                              *)
(* TRIVIAL_GROUP_COHOMOLOGY_COINDUCED).                                      *)

let MODULE_COMPLEX_TRIVIAL_COHOMOLOGY = prove
 (`!r (X:int->B group#(A->B->B)) d k.
        (!j. module r (X j)) /\
        (!j. module_homomorphism r (X j,X(j + &1)) (d j)) /\
        (!j x. x IN group_carrier(FST(X j))
               ==> d (j + &1) (d j x) = group_id(FST(X(j + &1 + &1)))) /\
        (!x. x IN group_carrier(FST(X k)) /\ d k x = group_id(FST(X(k + &1)))
             ==> ?y. y IN group_carrier(FST(X(k - &1))) /\ d (k - &1) y = x)
        ==> trivial_group
             (FST(quotient_module
                   (subgroup_generated (FST(X k))
                      (group_kernel (FST(X k),FST(X(k + &1))) (d k)),SND(X k))
                   (group_image (FST(X(k - &1)),FST(X k)) (d(k - &1)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex")))) THEN
  MP_TAC(SPEC_ALL MODULE_COMPLEX_KERNEL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(X:int->B group#(A->B->B)) k`;
    `group_kernel (FST((X:int->B group#(A->B->B)) k),FST(X(k + &1))) (d k)`;
    `group_image (FST((X:int->B group#(A->B->B))(k - &1)),FST(X k))
       (d(k - &1))`] SUBQUOTIENT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[quotient_module] THEN
  ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET; group_kernel; group_image; IN_ELIM_THM;
    IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let GROUP_SUM_GROUP_DELTA = prove
 (`!(A:C group) G (z:K) (b:K) (a:C).
        z IN group_carrier G /\ b IN group_carrier G /\ a IN group_carrier A
        ==> group_sum A (group_carrier G)
              (\g. if group_mul G z g = b then a else group_id A) = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A:C group`; `group_carrier(G:K group)`;
    `{group_mul G (group_inv G z) (b:K)}`;
    `\g:K. if group_mul G z g = b then (a:C) else group_id A`]
   GROUP_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; IN_SING; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
     GROUP_MUL_LID];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_SING; GROUP_MUL_RINV_CANCEL]);;

let GROUP_COINDUCED_DELTA_SUM = prove
 (`!r G (M:B group#(A->B->B)) (m:K->B).
        module r M /\ FINITE(group_carrier G) /\
        m IN group_carrier(FST(group_coinduced G {group_id G}
                                 (M:B group#(A->B->B)) (\g:K x:B. x)))
        ==> group_sum
              (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                     (\g:K x:B. x))) (group_carrier G)
             (\g. (group_coinduced_action (G:K group)) (group_inv G g)
                    (RESTRICTION (group_carrier G)
                       (\z:K. if z = group_id G then m g else
                                group_id(FST(M:B group#(A->B->B)))))) = m`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(TATE_COINDUCED_FACTS())) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  UNDISCH_TAC `(m:K->B) IN
               group_carrier(FST(group_coinduced G {group_id G}
                                   (M:B group#(A->B->B)) (\g:K x:B. x)))` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
             STRIP_ASSUME_TAC(REWRITE_RULE
              [CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS()))] th)) THEN
  SUBGOAL_THEN
    `!g:K. g IN group_carrier G ==> RESTRICTION (group_carrier G) (\z:K. if z =
     group_id G then (m:K->B) g else group_id(FST(M:B group#(A->B->B)))) IN
     group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
     (\g:K x:B. x)))`
                                      (LABEL_TAC "Fin") THENL
   [ASM_SMT_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
     GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
     (\g:K x:B. x))) (group_carrier G) (\g.
     (group_coinduced_action (G:K group)) (group_inv G g) (RESTRICTION
     (group_carrier G) (\z:K. if z = group_id G then (m:K->B) g else
     group_id(FST(M:B group#(A->B->B)))))) IN group_carrier(FST(group_coinduced
     G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)))`
                                         MP_TAC THENL
                                         [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS()))] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fext") (K ALL_TAC)) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
  ASM_CASES_TAC `(z:K) IN group_carrier G` THENL
   [ALL_TAC;
    ASM_SMT_TAC[IN_EXTENSIONAL_UNDEFINED]] THEN
  MP_TAC(ISPECL
   [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`; `\g:K x:B. x`;
    `group_carrier(G:K group)`;
    `\g:K. (group_coinduced_action (G:K group)) (group_inv G g)
       (RESTRICTION (group_carrier G)
          (\z:K. if z = group_id G then (m:K->B) g else
                   group_id(FST(M:B group#(A->B->B)))))`;
    `z:K`] GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
     (\g:K. if g = z then (m:K->B) g else group_id(FST M))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    REWRITE_TAC[group_coinduced_action] THEN
    ASM_SMT_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_DIV_EQ_ID; group_div];
    ASM_SIMP_TAC[GROUP_SUM_DELTA]]);;

let GROUP_HOMOMORPHISM_COINDUCED_DELTA = prove
 (`!r G (M:B group#(A->B->B)).
        module r M
        ==> group_homomorphism
             (FST M,FST(group_coinduced G {group_id G} M (\g:K x:B. x)))
             (\a. RESTRICTION (group_carrier G)
                    (\z:K. if z = group_id G then a else group_id(FST M)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS()))] THEN
    ASM_SMT_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                 (TATE_COINDUCED_FACTS())))))] THEN
    ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; GROUP_MUL_LID; GROUP_ID]]);;

let GROUP_TATE_COINDUCED_EXACT_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (x:(num->K)->K->B).
        module r M /\ FINITE(group_carrier G) /\
        x IN group_carrier(FST(group_cochains G
                                 (group_coinduced G {group_id G}
                                    (M:B group#(A->B->B)) (\g:K x:B. x)) 0)) /\
        group_coboundary G
          (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
            (group_coinduced_action (G:K group)) 0 x =
        group_id(FST(group_cochains G
                       (group_coinduced G {group_id G} (M:B group#(A->B->B))
                          (\g:K x:B. x)) 1))
        ==> ?y. y IN
                group_carrier(FST(group_cochains G
                                    (group_coinduced G {group_id G}
                                       (M:B group#(A->B->B))
                                         (\g:K x:B. x)) 0)) /\
                RESTRICTION (group_tuples G 0)
                 (\t. group_module_norm G
                        (group_coinduced G {group_id G} (M:B group#(A->B->B))
                           (\g:K x:B. x))
                             (group_coinduced_action (G:K group)) (y t)) = x`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(TATE_COINDUCED_FACTS())) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:K->B` (CONJUNCTS_THEN2 (LABEL_TAC "mI")
    (LABEL_TAC "xm" o GEN `t:num->K` o BETA_RULE o C AP_THM `t:num->K`)) o
    GEN_REWRITE_RULE I [GROUP_COCHAINS_0]) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS; GROUP_TUPLES_0; IN_UNIV; CONJUNCT1 LT] THEN
  SUBGOAL_THEN
    `!g. g IN group_carrier G ==> (group_coinduced_action (G:K group)) g
       (m:K->B) = m` (LABEL_TAC "minv") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `(\i:num. (g:K))`) THEN
    ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY; NUMSEG_SING; GROUP_SUM_SING; EVEN;
      GROUP_INV; IN_GROUP_TUPLES; CONJUNCT1(CONJUNCT2(ISPECL [`G:K group`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `1`] GROUP_COCHAINS))] THEN
    ASM_SMT_TAC[RESTRICTION; GROUP_RINV_UNIQUE; GROUP_INV; GROUP_INV_INV; IN_GROUP_TUPLES];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN group_carrier G ==> (m:K->B) z = m (group_id G)`
    (LABEL_TAC "mconst") THENL
   [X_GEN_TAC `z:K` THEN DISCH_TAC THEN
    USE_THEN "minv" (MP_TAC o SPEC `z:K`) THEN ANTS_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_coinduced_action] THEN
    DISCH_THEN(MP_TAC o C AP_THM `group_id G:K`) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:K->B) (group_id G) IN
                group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP; GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC `f = RESTRICTION (group_carrier G)
                   (\z:K. if z = group_id G then (m:K->B) (group_id G) else
                            group_id(FST(M:B group#(A->B->B))))` THEN
  SUBGOAL_THEN
    `(f:K->B) IN
     group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                         (\g:K x:B. x)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
     GROUP_ID];
    ALL_TAC] THEN
  EXISTS_TAC `\t:num->K. (f:K->B)` THEN
  ASM_REWRITE_TAC[IN_EXTENSIONAL; IN_UNIV; RESTRICTION_UNIV] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `t:num->K` THEN
  BETA_TAC THEN USE_THEN "xm" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
    `group_module_norm G
       (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
         (group_coinduced_action (G:K group)) (f:K->B) IN
         group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                             (\g:K x:B. x)))` MP_TAC THENL
   [REWRITE_TAC[group_module_norm; GROUP_SUM]; ALL_TAC] THEN
  USE_THEN "mI" MP_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS())); EXTENSIONAL; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mext") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "next") (K ALL_TAC)) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
  ASM_CASES_TAC `(z:K) IN group_carrier G` THENL
   [ALL_TAC; USE_THEN "mext"
      (fun th -> USE_THEN "next" (fun th' -> ASM_SIMP_TAC[]))] THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL
   [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`; `\g:K x:B. x`;
    `group_carrier(G:K group)`;
    `\g:K. (group_coinduced_action (G:K group)) g (f:K->B)`; `z:K`]
   GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_coinduced_action] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
     (\g:K. if group_mul G z g =
            group_id G then (m:K->B) (group_id G) else group_id(FST M))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    EXPAND_TAC "f" THEN ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `G:K group`; `z:K`; `group_id G:K`;
      `(m:K->B) (group_id G)`] GROUP_SUM_GROUP_DELTA) THEN
    ASM_SMT_TAC[GROUP_ID]]);;

let GROUP_TATE_COINDUCED_EXACT_MINUS_ONE = prove
 (`!r G (M:B group#(A->B->B)) (x:(num->K)->K->B).
        module r M /\ FINITE(group_carrier G) /\
        x IN group_carrier(FST(group_cochains G
                                 (group_coinduced G {group_id G}
                                    (M:B group#(A->B->B)) (\g:K x:B. x)) 0)) /\
        RESTRICTION (group_tuples G 0)
          (\t. group_module_norm G
                 (group_coinduced G {group_id G} (M:B group#(A->B->B))
                    (\g:K x:B. x)) (group_coinduced_action (G:K group)) (x t)) =
        group_id(FST(group_cochains G
                       (group_coinduced G {group_id G} (M:B group#(A->B->B))
                          (\g:K x:B. x)) 0))
        ==> ?y. y IN
                group_carrier(FST(group_cochains G
                                    (group_coinduced G {group_id G}
                                       (M:B group#(A->B->B))
                                         (\g:K x:B. x)) 1)) /\
                RESTRICTION (group_tuples (G:K group) (1 - 1))
                  (\s. group_mul
                         (FST(group_coinduced G {group_id G}
                                (M:B group#(A->B->B)) (\g:K x:B. x)))
                                  (group_sum (FST(group_coinduced G {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_carrier (G:K group))
                                                    (\g. (group_coinduced_action
                                                    (G:K group))
                                                    (group_inv (G:K group) g)
                                                    (y (\i. if i =
                                                    0 then g else s(i - 1)))))
                                                    (group_mul
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_sum
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x))) (1..1 - 1)
                                                    (\i. (if EVEN i then (\x. x)
                                                    else group_inv
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x))))
                                                    (group_sum
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_carrier (G:K group))
                                                    (\k. y (\l. if l < i -
                                                    1 then s l else if l = i -
                                                    1 then k else if l =
                                                    i then group_mul (G:K group)
                                                    (group_inv (G:K group) k)
                                                    (s(i - 1)) else
                                                    s(l - 1))))))
                                                    ((if EVEN 1 then (\x. x)
                                                    else group_inv
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x))))
                                                    (group_sum
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_carrier (G:K group))
                                                    (\g. y (\l. if l < 1 -
                                                    1 then s l else
                                                    g)))))) = x`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(TATE_COINDUCED_FACTS())) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:K->B` (CONJUNCTS_THEN2 (LABEL_TAC "mI")
    (LABEL_TAC "xm" o GEN `t:num->K` o BETA_RULE o C AP_THM `t:num->K`)) o
    GEN_REWRITE_RULE I [GROUP_COCHAINS_0]) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  USE_THEN "mI"
    (STRIP_ASSUME_TAC o
     REWRITE_RULE[CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS()))]) THEN
  SUBGOAL_THEN `group_sum (FST(M:B group#(A->B->B))) (group_carrier G) (m:K->B)
                = group_id(FST M)`
  (LABEL_TAC "msum") THENL
   [FIRST_X_ASSUM(MP_TAC o C AP_THM `(\i:num. group_id G:K)`) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(ISPECL [`G:K group`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`; `0`] GROUP_COCHAINS));
      RESTRICTION; GROUP_TUPLES_0; IN_UNIV] THEN
    USE_THEN "xm" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o C AP_THM `group_id G:K`) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(TATE_COINDUCED_FACTS())));
                                        group_module_norm] THEN
    MP_TAC(ISPECL
     [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`;
      `\g:K x:B. x`; `group_carrier(G:K group)`;
      `\g:K. (group_coinduced_action (G:K group)) g (m:K->B)`; `group_id G:K`]
     GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[group_coinduced_action; RESTRICTION; GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `y = RESTRICTION (group_tuples G 1)
                  (\t:num->K. RESTRICTION (group_carrier G)
                     (\z:K. if z = group_id G then (m:K->B) (t 0) else
                              group_id(FST(M:B group#(A->B->B)))))` THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G
                      ==> RESTRICTION (group_carrier G)
                           (\z:K. if z = group_id G then (m:K->B) g else
                                    group_id(FST(M:B group#(A->B->B))))
                          IN group_carrier(FST(group_coinduced G {group_id G}
                                                 (M:B group#(A->B->B))
                                                   (\g:K x:B. x)))`
                                                     (LABEL_TAC "Fin") THENL
   [ASM_SMT_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
     GROUP_ID];
    ALL_TAC] THEN
  EXISTS_TAC `y:(num->K)->K->B` THEN CONJ_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_TUPLES; RESTRICTION];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`G:K group`; `1`; `s:num->K`; `t:num->K`] GROUP_TUPLES_AGREE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(s:num->K) 0 = t 0` (fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SUB_REFL; GROUP_TUPLES_0; RESTRICTION_UNIV] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN BETA_TAC THEN
  USE_THEN "xm" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ;
              CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS); ARITH_EVEN] THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G ==> (y:(num->K)->K->B)
                (\i. if i = 0 then g else s(i - 1)) = RESTRICTION
                (group_carrier G) (\z:K. if z = group_id G then (m:K->B) g else
                group_id(FST(M:B group#(A->B->B)))) /\ y
                (\l. if l < 0 then s l else g) = RESTRICTION (group_carrier G)
                (\z:K. if z = group_id G then (m:K->B) g else
                group_id(FST(M:B group#(A->B->B))))`
  (LABEL_TAC "yev") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "y" THEN
    ASM_SMT_TAC[RESTRICTION; IN_GROUP_TUPLES];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                      (\g:K x:B. x))) (group_carrier G)
                 (\g. (group_coinduced_action (G:K group)) (group_inv G g)
                        ((y:(num->K)->K->B)
                           (\i. if i = 0 then g else s(i - 1)))) = m`
  SUBST1_TAC THENL
   [MP_TAC(SPEC_ALL GROUP_COINDUCED_DELTA_SUM) THEN
    ASM_SMT_TAC[GROUP_SUM_EQ];
    SUBGOAL_THEN
      `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                        (\g:K x:B. x))) (group_carrier G)
                 (\g. (y:(num->K)->K->B) (\l. if l < 0 then s l else g)) =
                 group_id(FST(group_coinduced G {group_id G}
                                (M:B group#(A->B->B)) (\g:K x:B. x)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
      `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                        (\g:K x:B. x))) (group_carrier G)
                   (\g. (y:(num->K)->K->B) (\l. if l < 0 then s l else g)) IN
                   group_carrier(FST(group_coinduced G {group_id G}
                                       (M:B group#(A->B->B)) (\g:K x:B. x)))`
    MP_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS()))] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lext") (K ALL_TAC)) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(TATE_COINDUCED_FACTS())))] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
    ASM_CASES_TAC `(z:K) IN group_carrier G` THENL
     [ALL_TAC;
      ASM_SMT_TAC[IN_EXTENSIONAL_UNDEFINED; RESTRICTION]] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`;
      `\g:K x:B. x`; `group_carrier(G:K group)`;
      `\g:K. (y:(num->K)->K->B) (\l. if l < 0 then s l else g)`; `z:K`]
     GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g:K. if z = group_id G then (m:K->B) g else group_id(FST M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION];
      ASM_SMT_TAC[GROUP_SUM_ID; ETA_AX]];
    ASM_SMT_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_RID]]]);;

let GROUP_TATE_COINDUCED_HOMOTOPY_FACE = prove
 (`!r G (M:B group#(A->B->B)) m (c:(num->K)->K->B) i (s:num->K).
        module r M /\ FINITE(group_carrier G) /\
        (!t. t IN group_tuples G m
             ==> c t IN group_carrier(FST(group_coinduced G {group_id G}
                                            (M:B group#(A->B->B))
                                            (\g:K x:B. x)))) /\
        1 <= m /\ 1 <= i /\ i <= SUC m /\ s IN group_tuples G m
        ==> (if i = 0 then group_sum
               (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                      (\g:K x:B. x))) (group_carrier G)
                        (\g. (group_coinduced_action (G:K group))
                               (group_inv G g)
                                 ((RESTRICTION (group_tuples G (SUC m))
                                     (\t. RESTRICTION (group_carrier G)
                                            (\z:K. if z =
                                            group_id G then (c:(num->K)->K->B)
                                            (t o SUC) (t 0) else
                                            group_id(FST(M:B
                                            group#(A->B->B))))))
                                            (\j. if j = 0 then g else
                                            s(j - 1)))) else group_sum
                                            (FST(group_coinduced G {group_id G}
                                            (M:B group#(A->B->B))
                                            (\g:K x:B. x))) (group_carrier G)
                                            (\k. (RESTRICTION
                                            (group_tuples G (SUC m))
                                            (\t. RESTRICTION (group_carrier G)
                                            (\z:K. if z =
                                            group_id G then (c:(num->K)->K->B)
                                            (t o SUC) (t 0) else
                                            group_id(FST(M:B
                                            group#(A->B->B))))))
                                            (\l. if l < i - 1 then s l else if l
                                            = i - 1 then k else if l =
                                            i then group_mul G (group_inv G k)
                                            (s(i - 1)) else s(l - 1)))) =
            RESTRICTION (group_carrier G)
              (\z:K. if z =
                     group_id G then
                       ((if i - 1 =
                         0 then group_sum
                           (FST(group_coinduced G {group_id G}
                                  (M:B group#(A->B->B)) (\g:K x:B. x)))
                                    (group_carrier G)
                                      (\g. (group_coinduced_action (G:K group))
                                             (group_inv G g)
                                               (c (\j. if j =
                                                0 then g else
                                                ((s:num->K) o SUC)(j - 1))))
                                                else group_sum
                                                (FST(group_coinduced G
                                                {group_id G}
                                                (M:B group#(A->B->B))
                                                (\g:K x:B. x)))
                                                (group_carrier G)
                                                (\k. c (\l. if l < i - 1 -
                                                1 then ((s:num->K) o SUC) l else
                                                if l = i - 1 -
                                                1 then k else if l = i -
                                                1 then group_mul G
                                                (group_inv G k)
                                                (((s:num->K) o SUC)(i - 1 - 1))
                                                else ((s:num->K) o SUC)(l -
                                                1))))) ((s:num->K) 0) else
                                                group_id(FST(M:B
                                                group#(A->B->B))))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(TATE_COINDUCED_FACTS())) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  ASSUME_TAC(REWRITE_RULE[IN_GROUP_TUPLES]
               (ASSUME `(s:num->K) IN group_tuples G m`)) THEN
  SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k:K. k IN group_carrier G
                ==> (\l. if l < i - 1 then (s:num->K) l else if l = i - 1 then k
                         else if l = i then group_mul G (group_inv G k)
                           (s(i - 1)) else s(l - 1))
                    IN group_tuples G (SUC m)` (LABEL_TAC "utup") THENL
   [X_GEN_TAC `k:K` THEN DISCH_TAC THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
    X_GEN_TAC `l:num` THEN
    DISCH_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    TRY(MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
    (\g:K x:B. x))) (group_carrier G) (\k:K. (\a. RESTRICTION (group_carrier G)
    (\z:K. if z = group_id G then a else group_id(FST M))) ((c:(num->K)->K->B)
    ((\l. if l < i - 1 then (s:num->K) l else if l = i - 1 then k else if l = i
    then group_mul G (group_inv G k) (s(i - 1)) else s(l - 1)) o SUC) ((\l. if
    l < i - 1 then (s:num->K) l else if l = i - 1 then k else if l = i then
    group_mul G (group_inv G k) (s(i - 1)) else s(l - 1)) 0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  BETA_TAC THEN
  W(fun (_,gl) -> let l = lhs gl in
     let gsum, lam = dest_comb l in
     let k, body = dest_abs lam in
     let z, cnd = dest_abs(rand body) in
     let arg = rand(rator cnd) in
     let dlam = `\a:B. RESTRICTION (group_carrier (G:K group))
                   (\z:K. if z = group_id G then a else
                            group_id(FST(M:B group#(A->B->B))))` in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                           (\g:K x:B. x))`;
                    dlam; `group_carrier(G:K group)`; mk_abs(k, arg)]
                      GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; MATCH_MP GROUP_HOMOMORPHISM_COINDUCED_DELTA (ASSUME `module (r:A
      ring) (M:B group#(A->B->B))`)] THEN
    X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    USE_THEN "utup" (MP_TAC o SPEC `k:K`) THEN ANTS_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
      `(c:(num->K)->K->B)
         ((\l. if l < i - 1 then (s:num->K) l else if l = i - 1 then k
                    else if l = i then group_mul G (group_inv G k) (s(i - 1))
                      else s(l - 1)) o SUC) IN
                  group_carrier(FST(group_coinduced G {group_id G}
                                      (M:B group#(A->B->B)) (\g:K x:B. x)))`
                                        MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[IN_GROUP_TUPLES; o_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(s:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1; ARITH_RULE `SUC x = 1 <=> x = 0`;
                CONJUNCT1 LT] THEN
    MP_TAC(ISPECL
     [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`;
      `\g:K x:B. x`; `group_carrier(G:K group)`;
      `\g:K. group_coinduced_action G (group_inv G g)
              ((c:(num->K)->K->B) (\j. if j = 0 then g else s(SUC(j - 1))))`;
      `(s:num->K) 0`] GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[IN_GROUP_TUPLES];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[group_coinduced_action; RESTRICTION] THEN
    MP_TAC(ISPECL
     [`G:K group`; `FST(M:B group#(A->B->B))`; `(s:num->K) 0`;
      `\k:K. (c:(num->K)->K->B)
         (\x. if x = 0 then group_mul G (group_inv G k) (s 0) else s x) k`]
     GROUP_SUM_LEFT_TRANSLATE) THEN
    ANTS_TAC THENL
    [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
     DISCH_THEN(SUBST1_TAC o SYM)] THEN
    BETA_TAC THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `G:K group`;
      `\k:K. (c:(num->K)->K->B)
         (\x. if x = 0 then group_mul G (group_inv G (group_mul G (s 0) k))
                (s 0) else s x)
               (group_mul G (s 0) k)`;
      `group_carrier(G:K group)`] GROUP_SUM_INV_REINDEX) THEN
    ANTS_TAC THENL
    [ASM_SMT_TAC[GROUP_INV; MODULE_IMP_ABELIAN_GROUP];
                    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    BETA_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    BETA_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[GROUP_INV_INV;
      GROUP_INV; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
    SUBGOAL_THEN `2 <= i /\ 0 < i - 1 /\ ~(i - 1 = 0)` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k:K. k IN group_carrier G
                ==> (\l. if l < i - 1 - 1 then (s:num->K)(SUC l) else if l = i -
                         1 - 1 then k
                         else if l = i -
                         1 then group_mul G (group_inv G k) (s(SUC(i - 1 - 1)))
                         else s(SUC(l - 1))) IN group_tuples G m`
                           (LABEL_TAC "wtup") THENL
   [ASM_SMT_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`; `\g:K x:B. x`;
    `group_carrier(G:K group)`;
    `\k:K. (c:(num->K)->K->B)
       (\l. if l < i - 1 - 1 then (s:num->K)(SUC l) else if l = i - 1 - 1 then k
            else if l = i -
            1 then group_mul G (group_inv G k) (s(SUC(i - 1 - 1)))
            else s(SUC(l - 1)))`;
    `(s:num->K) 0`] GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]]);;

let GROUP_TATE_COINDUCED_EXACT_NEGATIVE = prove
 (`!r G (M:B group#(A->B->B)) m (c:(num->K)->K->B).
        module r M /\ FINITE(group_carrier G) /\ 1 <= m /\
        c IN group_carrier(FST(group_cochains G
                                 (group_coinduced G {group_id G}
                                    (M:B group#(A->B->B)) (\g:K x:B. x)) m)) /\
        RESTRICTION (group_tuples (G:K group) (m - 1))
          (\s. group_mul
                 (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                        (\g:K x:B. x)))
                          (group_sum (FST(group_coinduced G {group_id G}
                                            (M:B group#(A->B->B))
                                            (\g:K x:B. x)))
                                            (group_carrier (G:K group))
                                            (\g. ((group_coinduced_action
                                            (G:K group):K->(K->B)->K->B))
                                            (group_inv (G:K group) g)
                                            (c (\i. if i =
                                            0 then g else s(i - 1)))))
                                            (group_mul (FST(group_coinduced G
                                            {group_id G} (M:B group#(A->B->B))
                                            (\g:K x:B. x)))
                                            (group_sum (FST(group_coinduced G
                                            {group_id G} (M:B group#(A->B->B))
                                            (\g:K x:B. x))) (1..m - 1)
                                            (\i. (if EVEN i then (\x. x) else
                                            group_inv (FST(group_coinduced G
                                            {group_id G} (M:B group#(A->B->B))
                                            (\g:K x:B. x))))
                                            (group_sum (FST(group_coinduced G
                                            {group_id G} (M:B group#(A->B->B))
                                            (\g:K x:B. x)))
                                            (group_carrier (G:K group))
                                            (\k. c (\l. if l < i -
                                            1 then s l else if l = i -
                                            1 then k else if l =
                                            i then group_mul (G:K group)
                                            (group_inv (G:K group) k) (s(i - 1))
                                            else s(l - 1))))))
                                            ((if EVEN (m) then (\x. x) else
                                            group_inv (FST(group_coinduced G
                                            {group_id G} (M:B group#(A->B->B))
                                            (\g:K x:B. x))))
                                            (group_sum (FST(group_coinduced G
                                            {group_id G} (M:B group#(A->B->B))
                                            (\g:K x:B. x)))
                                            (group_carrier (G:K group))
                                            (\g. c (\l. if l < m -
                                            1 then s l else g)))))) =
                                            group_id(FST(group_cochains G
                                            (group_coinduced G {group_id G}
                                            (M:B group#(A->B->B)) (\g:K x:B. x))
                                            (m - 1)))
        ==> ?e. e IN
                group_carrier(FST(group_cochains G
                                    (group_coinduced G {group_id G}
                                       (M:B group#(A->B->B)) (\g:K x:B. x))
                                         (SUC m))) /\
                RESTRICTION (group_tuples (G:K group) (SUC m - 1))
                  (\s. group_mul
                         (FST(group_coinduced G {group_id G}
                                (M:B group#(A->B->B)) (\g:K x:B. x)))
                                  (group_sum (FST(group_coinduced G {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_carrier (G:K group))
                                                    (\g.
                                                    ((group_coinduced_action
                                                    (G:K
                                                    group):K->(K->B)->K->B))
                                                    (group_inv (G:K group) g)
                                                    (e (\i. if i =
                                                    0 then g else s(i - 1)))))
                                                    (group_mul
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_sum
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (1..SUC m - 1)
                                                    (\i. (if EVEN i then (\x. x)
                                                    else group_inv
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x))))
                                                    (group_sum
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_carrier (G:K group))
                                                    (\k. e (\l. if l < i -
                                                    1 then s l else if l = i -
                                                    1 then k else if l =
                                                    i then group_mul (G:K group)
                                                    (group_inv (G:K group) k)
                                                    (s(i - 1)) else
                                                    s(l - 1))))))
                                                    ((if EVEN (SUC m) then
                                                    (\x. x) else group_inv
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x))))
                                                    (group_sum
                                                    (FST(group_coinduced G
                                                    {group_id G}
                                                    (M:B group#(A->B->B))
                                                    (\g:K x:B. x)))
                                                    (group_carrier (G:K group))
                                                    (\g. e (\l. if l < SUC m -
                                                    1 then s l else
                                                    g)))))) = c`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(TATE_COINDUCED_FACTS())) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]
           (ASSUME `(c:(num->K)->K->B) IN
                    group_carrier(FST(group_cochains G
                                        (group_coinduced G {group_id G}
                                           (M:B group#(A->B->B))
                                             (\g:K x:B. x)) m))`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cext")
               (CONJUNCTS_THEN2 (LABEL_TAC "cval") (LABEL_TAC "cdep"))) THEN
  SUBGOAL_THEN `!a:B. a IN group_carrier(FST M)
                ==> RESTRICTION (group_carrier G)
                      (\z:K. if z = group_id G then a else
                               group_id(FST(M:B group#(A->B->B))))
                    IN group_carrier(FST(group_coinduced G {group_id G}
                                           (M:B group#(A->B->B))
                                             (\g:K x:B. x)))`
                                               (LABEL_TAC "Din") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SIMP_TAC[CONJUNCT1(CONJUNCT2(TATE_COINDUCED_FACTS())); RESTRICTION_IN_EXTENSIONAL;
      RESTRICTION] THEN ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!t. t IN group_tuples G (SUC m) ==> (c:(num->K)->K->B) (t o SUC) (t 0) IN
     group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "cpt") THENL
   [X_GEN_TAC `t:num->K` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `(c:(num->K)->K->B) (t o SUC) IN
       group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                           (\g:K x:B. x)))` MP_TAC THENL
     [ASM_SIMP_TAC[IN_GROUP_TUPLES; o_THM; LT_SUC];
      ASM_SIMP_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP; LT_0]];
    ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION (group_tuples G (SUC m))
                (\t. RESTRICTION (group_carrier G)
                       (\z:K. if z =
                              group_id G then (c:(num->K)->K->B) (t o SUC) (t 0)
                                else group_id(FST(M:B group#(A->B->B)))))` THEN
  SUBGOAL_THEN
    `RESTRICTION (group_tuples G (SUC m)) (\t. RESTRICTION (group_carrier G)
     (\z:K. if z = group_id G then (c:(num->K)->K->B) (t o SUC) (t 0) else
     group_id(FST(M:B group#(A->B->B))))) IN group_carrier(FST(group_cochains G
     (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
     (SUC m)))` (LABEL_TAC "ein") THENL
   [REWRITE_TAC[IN_GROUP_COCHAINS; RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
                           REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL
       [`G:K group`; `SUC m`; `s:num->K`; `t:num->K`] GROUP_TUPLES_AGREE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
        `(c:(num->K)->K->B) (s o SUC) = c (t o SUC) /\ (s:num->K) 0 = t 0`
      (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[o_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(TATE_INSTANCE []
   [`r:A ring`; `G:K group`;
    `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`;
    `RESTRICTION (group_tuples G (SUC m))
       (\t. RESTRICTION (group_carrier G)
              (\z:K. if z = group_id G then (c:(num->K)->K->B) (t o SUC) (t 0)
                       else group_id(FST(M:B group#(A->B->B)))))`;
    `SUC m`] GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_COCHAINS];
    DISCH_THEN(LABEL_TAC "UE" o REWRITE_RULE[SUC_SUB1])] THEN
  MP_TAC(TATE_INSTANCE []
   [`r:A ring`; `G:K group`;
    `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`; `c:(num->K)->K->B`;
    `m:num`] GROUP_TATE_BOUNDARY_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[] THEN
    USE_THEN "cval" ACCEPT_TAC ORELSE
    (CONJ_TAC THEN TRY(USE_THEN "cval" ACCEPT_TAC) THEN
     USE_THEN "cdep" ACCEPT_TAC);
    DISCH_THEN(LABEL_TAC "UC")] THEN
  REWRITE_TAC[SUC_SUB1] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:num->K` THEN
  ASM_CASES_TAC `(s:num->K) IN group_tuples G m` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RESTRICTION; IN_EXTENSIONAL]] THEN
  USE_THEN "UE"
    (fun th -> REWRITE_TAC[MATCH_MP th
                             (ASSUME `(s:num->K) IN group_tuples G m`)]) THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_SUC_LEFT (lhs gl))) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[EVEN; GROUP_SUM];
   DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EVEN] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [o_DEF] THEN BETA_TAC THEN
  REWRITE_TAC[NOT_SUC] THEN
  SUBGOAL_THEN
    `(c:(num->K)->K->B) s IN
     group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                         (\g:K x:B. x)))` ASSUME_TAC THENL
   [USE_THEN "cval" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
     (\g:K x:B. x))) (group_carrier G) (\g. (group_coinduced_action
     (G:K group):K->(K->B)->K->B) (group_inv G g) ((RESTRICTION
     (group_tuples G (SUC m)) (\t. RESTRICTION (group_carrier G) (\z:K. if z =
     group_id G then (c:(num->K)->K->B) (t o SUC) (t 0) else
     group_id(FST(M:B group#(A->B->B))))))
     (\j. if j = 0 then g else (s:num->K)(j - 1)))) = c s`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K
      x:B. x))) (group_carrier G) (\g. (group_coinduced_action (G:K group):K->(K->B)->K->B)
      (group_inv G g) (RESTRICTION (group_carrier G) (\z:K. if z = group_id G then
      (c:(num->K)->K->B) s g else group_id(FST(M:B group#(A->B->B))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(\j. if j = 0 then g else (s:num->K)(j - 1)) IN
                    group_tuples G (SUC m)` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_GROUP_TUPLES];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(\j. if j = 0 then g else (s:num->K)(j - 1)) o SUC = s`
        (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; NOT_SUC; SUC_SUB1];
      MATCH_MP_TAC GROUP_COINDUCED_DELTA_SUM THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(fun (_,gl) -> let sm = rand(lhs gl) in
     SUBGOAL_THEN
       (mk_eq(sm, `group_id(FST(group_coinduced G {group_id G}
                                  (M:B group#(A->B->B)) (\g:K x:B. x)))`))
                                    SUBST1_TAC) THENL
   [ALL_TAC; ASM_SIMP_TAC[GROUP_MUL_RID]] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
    (\g:K x:B. x))) (0..m) (\x. (if EVEN(SUC x) then (\x. x) else group_inv
    (FST(group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))))
    ((\a:B. RESTRICTION (group_carrier (G:K group)) (\z:K. if z = group_id G
    then a else group_id(FST(M:B group#(A->B->B))))) ((if x = 0 then group_sum
    (FST(group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)))
    (group_carrier G) (\g. (group_coinduced_action (G:K group):K->(K->B)->K->B)
    (group_inv G g) ((c:(num->K)->K->B) (\j. if j = 0 then g else
    ((s:num->K) o SUC)(j - 1)))) else group_sum (FST(group_coinduced G
    {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))) (group_carrier G) (\k. c
    (\l. if l < x - 1 then (s o SUC) l else if l = x - 1 then k else if l = x
    then group_mul G (group_inv G k) ((s o SUC)(x - 1)) else
    (s o SUC)(l - 1)))) ((s:num->K) 0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `m:num`;
      `c:(num->K)->K->B`; `SUC x`; `s:num->K`]
     GROUP_TATE_COINDUCED_HOMOTOPY_FACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:num->K) o SUC IN group_tuples G (m - 1)` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:num->K) IN group_tuples G m` THEN
    REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!f:K->B z. f IN
     group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                         (\g:K x:B. x))) /\ z IN group_carrier G
                         ==> f z IN group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "ev") THENL
   [ASM_SIMP_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!f:K->B z. z IN group_carrier G
     ==> group_inv
           (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                  (\g:K x:B. x))) f z =
                  group_inv (FST(M:B group#(A->B->B))) (f z)`
  (LABEL_TAC "invev") THENL
   [ASM_SIMP_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(D:B->K->B) (Ff:num->K->B). group_homomorphism
                (FST(M:B group#(A->B->B)), FST(group_coinduced G {group_id G}
                (M:B group#(A->B->B)) (\g:K x:B. x))) D /\ (!x. Ff x IN
                group_carrier(FST(group_coinduced G {group_id G}
                (M:B group#(A->B->B)) (\g:K x:B. x)))) ==> group_sum
                (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                (\g:K x:B. x))) (0..m) (\x. (if EVEN(SUC x) then (\x. x) else
                group_inv (FST(group_coinduced G {group_id G}
                (M:B group#(A->B->B)) (\g:K x:B. x))))
                (D (Ff x ((s:num->K) 0)))) = D (group_inv (FST(group_coinduced
                G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))) (group_sum
                (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                (\g:K x:B. x))) (0..m) (\x. (if EVEN x then (\x. x) else
                group_inv (FST(group_coinduced G {group_id G}
                (M:B group#(A->B->B)) (\g:K x:B. x)))) (Ff x))) (s 0))`
  (LABEL_TAC "AUX") THENL
   [GEN_TAC THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Fin")) THEN
    SUBGOAL_THEN
      `!x. (if EVEN x then (\x. x) else group_inv
              (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                     (\g:K x:B. x)))) ((Ff:num->K->B) x) IN
                     group_carrier(FST(group_coinduced G {group_id G}
                                        (M:B group#(A->B->B)) (\g:K x:B. x)))`
    (LABEL_TAC "Fsg") THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))`;
      `0..m`;
      `\x. (if EVEN x then (\x. x) else group_inv
              (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                     (\g:K x:B. x)))) ((Ff:num->K->B) x)`]
     ABELIAN_GROUP_SUM_INV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MP_TAC(ISPECL
     [`G:K group`; `{group_id(G:K group)}`; `M:B group#(A->B->B)`;
      `\g:K x:B. x`; `0..m`;
      `\x. group_inv
         (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                (\g:K x:B. x)))
                  ((if EVEN x then (\x. x) else group_inv
                      (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                             (\g:K x:B. x)))) ((Ff:num->K->B) x))`;
      `(s:num->K) 0`] GROUP_COINDUCED_GROUP_SUM_EVAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; GROUP_INV];
      BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`;
      `FST(group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))`;
      `D:B->K->B`; `0..m`;
      `\x. group_inv (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x))) ((if EVEN x then (\x. x) else group_inv
       (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)))) ((Ff:num->K->B) x)) ((s:num->K) 0)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; GROUP_INV];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[EVEN; GROUP_HOMOMORPHISM_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  USE_THEN "AUX"
    (MP_TAC o SPECL
       [`(\a:B. RESTRICTION (group_carrier (G:K group))
                  (\z:K. if z = group_id G then a else
                           group_id(FST(M:B group#(A->B->B)))))`;
        `\x:num. (if x = 0 then group_sum (FST(group_coinduced G {group_id G}
         (M:B group#(A->B->B)) (\g:K x:B. x))) (group_carrier G) (\g.
         (group_coinduced_action (G:K group):K->(K->B)->K->B) (group_inv G g)
         ((c:(num->K)->K->B) (\j. if j = 0 then g else
         ((s:num->K) o SUC)(j - 1)))) else group_sum (FST(group_coinduced G
         {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))) (group_carrier G)
         (\k. c (\l. if l < x - 1 then (s o SUC) l else if l = x - 1 then k
         else if l = x then group_mul G (group_inv G k) ((s o SUC)(x - 1)) else
         (s o SUC)(l - 1))))`]
       ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COINDUCED_DELTA; GROUP_SUM];
    BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
    `group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
     (\g:K x:B. x))) (0..m) (\x. (if EVEN x then (\x. x) else group_inv
     (FST(group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))))
     (if x = 0 then group_sum (FST(group_coinduced G {group_id G}
     (M:B group#(A->B->B)) (\g:K x:B. x))) (group_carrier G) (\g.
     (group_coinduced_action (G:K group):K->(K->B)->K->B) (group_inv G g)
     ((c:(num->K)->K->B) (\j. if j = 0 then g else ((s:num->K) o SUC)(j - 1))))
     else group_sum (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
     (\g:K x:B. x))) (group_carrier G) (\k. c (\l. if l < x - 1 then (s o SUC)
     l else if l = x - 1 then k else if l = x then group_mul G (group_inv G k)
     ((s o SUC)(x - 1)) else (s o SUC)(l - 1))))) =
     group_id(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
     (\g:K x:B. x)))`
                                 SUBST1_TAC THENL
   [ASM_SMT_TAC[GROUP_COCHAINS; RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_COINDUCED_TRIVIAL_SUBGROUP; RESTRICTION; COND_ID]);;

let GROUP_TATE_COHOMOLOGY_COINDUCED = prove
 (`!r G (M:B group#(A->B->B)) k.
        module r M /\ FINITE(group_carrier G)
        ==> trivial_group
             (FST(group_tate_cohomology G
                    (group_coinduced G {group_id G} M (\g:K x:B. x))
                                          (group_coinduced_action G) k))`,
  let exact deg ths fin =
    MP_TAC(ISPECL
     [`r:A ring`;
      `\j:int. group_cochains (G:K group)
         (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
           (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
      `(D:K group->int->((num->K)->K->B)->(num->K)->K->B) G`; deg]
     MODULE_COMPLEX_TRIVIAL_COHOMOLOGY) THEN ANTS_TAC THENL
     [BETA_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[MODULE_GROUP_COCHAINS];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        TATE_UNFOLD_TAC THEN REWRITE_TAC ths THEN
        X_GEN_TAC `x:(num->K)->K->B` THEN STRIP_TAC THEN fin];
      BETA_TAC THEN TATE_UNFOLD_TAC THEN
      REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TATE_NAMES_TAC ""
   [`group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `group_coinduced_action (G:K group):K->(K->B)->K->B`] THEN
  ASSUME_TAC(CONJUNCT1(TATE_COINDUCED_FACTS())) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL
   [`r:A ring`; `G:K group`;
    `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`] THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (DISJ_CASES_THEN2 SUBST1_TAC
      (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_TAC `n:num`)))
   (SPEC `k:int` GROUP_TATE_INT_CASES) THENL
   [ASM_SMT_TAC[GROUP_TATE_COHOMOLOGY_POSITIVE; TRIVIAL_GROUP_COHOMOLOGY_COINDUCED;
     MODULE_IMP_ABELIAN_GROUP_GEN];
    exact `&0:int`
     [INT_ARITH `&0:int <= &0`; INT_ARITH `&0 + &1:int = &1`;
      INT_ARITH `&0:int <= &1`; INT_ARITH `&0 - &1:int = --(&1)`;
      INT_ARITH `~(&0:int <= --(&1))`;
      INT_ARITH `--(--(&1)) - &1:int = &0`; NUM_OF_INT_OF_NUM]
     (MP_TAC(SPEC_ALL GROUP_TATE_COINDUCED_EXACT_ZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);
    exact `--(&1):int`
     [INT_ARITH `~(&0:int <= --(&1))`; INT_ARITH `--(--(&1)) - &1:int = &0`;
      INT_ARITH `--(&1) + &1:int = &0`; INT_ARITH `&0:int <= &0`;
      INT_ARITH `~(&0:int <= --(&1) - &1)`;
      INT_ARITH `--(--(&1) - &1) - &1:int = &1`;
      INT_ARITH `~(--(&1) - &1:int = --(&1))`; NUM_OF_INT_OF_NUM]
     (MP_TAC(SPEC_ALL GROUP_TATE_COINDUCED_EXACT_MINUS_ONE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);
    SUBGOAL_THEN `~(&0:int <= k) /\
                ~(k:int = --(&1)) /\
                ~(&0:int <= k + &1) /\
                ~(&0:int <= k - &1) /\
                ~(k - &1:int = --(&1)) /\
                num_of_int(--k - &1) = n + 1 /\
                num_of_int(--(k + &1) - &1) = (n + 1) - 1 /\
                num_of_int(--(k - &1) - &1) = SUC(n + 1)` STRIP_ASSUME_TAC
                  THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    exact `k:int`
     [ASSUME `~(&0:int <= k)`; ASSUME `~(k:int = --(&1))`;
      ASSUME `~(&0:int <= k + &1)`; ASSUME `~(&0:int <= k - &1)`;
      ASSUME `~(k - &1:int = --(&1))`;
      ASSUME `num_of_int(--k - &1) = n + 1`;
      ASSUME `num_of_int(--(k + &1) - &1) = (n + 1) - 1`;
      ASSUME `num_of_int(--(k - &1) - &1) = SUC(n + 1)`]
     (MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `n + 1`;
        `x:(num->K)->K->B`] GROUP_TATE_COINDUCED_EXACT_NEGATIVE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `1 <= n + 1`]; DISCH_THEN ACCEPT_TAC])]);;

(* ------------------------------------------------------------------------- *)
(* Classes, the identity and composition.                                    *)
(* ------------------------------------------------------------------------- *)

(* In an int-indexed complex, every class contains its select                *)
(* representative, its elements are cocycles, and classes sharing an element *)
(* are equal (MODULE_COMPLEX_CLASS); the same for Hhat^k                     *)
(* (GROUP_TATE_COHOMOLOGY_CLASS). Hence the induced map of the identity is   *)
(* the identity (GROUP_TATE_COHOMOLOGY_MAP_ID) and the induced map of a      *)
(* composite is the composite (GROUP_TATE_COHOMOLOGY_MAP_COMPOSE).           *)

let GROUP_TATE_COHOMOLOGY_CLASS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) k.
        group_module r G M act /\ FINITE(group_carrier G)
        ==> (!x. x IN group_carrier(FST(group_tate_cohomology G M act k))
                 ==> (@c. c IN x) IN x) /\
            (!x y c. x IN group_carrier(FST(group_tate_cohomology G M act k)) /\
                     y IN group_carrier(FST(group_tate_cohomology G M act k)) /\
                     c IN x /\ c IN y
                     ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:int. group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`;
    `\j:int. group_tate_cohomology (G:K group) (M:B group#(A->B->B))
       (act:K->B->B) j`;
    `k:int`] MODULE_COMPLEX_CLASS) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; GROUP_MODULE_IMP_MODULE] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let GROUP_TATE_COHOMOLOGY_MAP_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) k x.
        group_module r G M act /\ FINITE(group_carrier G) /\
        x IN group_carrier(FST(group_tate_cohomology G M act k))
        ==> group_tate_cohomology_map G M act k (\y. y) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `\y:B. y`; `k:int`]
                GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "inc" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "rep")) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sel") (LABEL_TAC "eq")) THEN
  SUBGOAL_THEN `(@c:(num->K)->B. c IN x) IN x` ASSUME_TAC THENL
   [USE_THEN "sel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "eq" MATCH_MP_TAC THEN EXISTS_TAC `@c:(num->K)->B. c IN x` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "inc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    FIRST_ASSUM ACCEPT_TAC] THEN
  USE_THEN "rep" (MP_TAC o SPECL [`x:((num->K)->B)->bool`;
                                  `@c:(num->K)->B. c IN x`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `if &0 <= k then num_of_int k else num_of_int(--k - &1)`;
                 `@c:(num->K)->B. c IN x`] GROUP_COCHAIN_MAP_ID) THEN
  ASM_SMT_TAC[GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN]);;

let GROUP_TATE_COHOMOLOGY_MAP_COMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) (P:D group#(A->D->D)) (act'':K->D->D) u v k x.
        group_module r G M act /\ group_module r G N act' /\
        group_module r G P act'' /\ FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        group_module_homomorphism r G (N,P) (act',act'') v /\
        x IN group_carrier(FST(group_tate_cohomology G M act k))
        ==> group_tate_cohomology_map G P act'' k (v o u) x =
            group_tate_cohomology_map G P act'' k v
             (group_tate_cohomology_map G N act' k u x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incu" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "repu")) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `P:D group#(A->D->D)`; `act'':K->D->D`;
                 `v:C->D`; `k:int`] GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incv" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "repv")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `P:D group#(A->D->D)`; `act'':K->D->D`; `(v:C->D) o (u:B->C)`; `k:int`]
   GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_SMT_TAC[GROUP_MODULE_HOMOMORPHISM_COMPOSE; MODULE_HOMOMORPHISM_IN_CARRIER;
    GROUP_TATE_COHOMOLOGY_CLASS; GROUP_COCHAIN_MAP_COMPOSE]);;


(* ------------------------------------------------------------------------- *)
(* Naturality of the connecting map.                                         *)
(* ------------------------------------------------------------------------- *)

(* For a morphism (f1,f2,f3) of short exact sequences of complexes, f1 on    *)
(* cohomology after the connecting map of the first sequence is the          *)
(* connecting map of the second after f3                                     *)
(* (MODULE_COMPLEX_CONNECTING_NATURAL).                                      *)

let MODULE_COMPLEX_CONNECTING_NATURAL = prove
 (`!r (X1:int->B group#(A->B->B)) d1 (X2:int->C group#(A->C->C)) d2
     (X3:int->D group#(A->D->D)) d3 u v
     (Y1:int->E group#(A->E->E)) e1 (Y2:int->F group#(A->F->F)) e2
     (Y3:int->Q group#(A->Q->Q)) e3 u' v' f1 f2 f3
     (H1:int->(B->bool)group#(A->(B->bool)->B->bool))
       (H3:int->(D->bool)group#(A->(D->bool)->D->bool))
     (J1:int->(E->bool)group#(A->(E->bool)->E->bool))
       (J3:int->(Q->bool)group#(A->(Q->bool)->Q->bool)) k x.
        (!j. module r (X1 j) /\ module r (X2 j) /\ module r (X3 j)) /\
        (!j. module_homomorphism r (X1 j,X1(j + &1)) (d1 j) /\
             module_homomorphism r (X2 j,X2(j + &1)) (d2 j) /\
             module_homomorphism r (X3 j,X3(j + &1)) (d3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> d1 (j + &1) (d1 j x) = group_id(FST(X1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> d2 (j + &1) (d2 j x) = group_id(FST(X2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> d3 (j + &1) (d3 j x) = group_id(FST(X3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (X1 j,X2 j,X3 j) (u j,v j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> u (j + &1) (d1 j x) = d2 j (u j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> v (j + &1) (d2 j x) = d3 j (v j x)) /\
        (!j. module r (Y1 j) /\ module r (Y2 j) /\ module r (Y3 j)) /\
        (!j. module_homomorphism r (Y1 j,Y1(j + &1)) (e1 j) /\
             module_homomorphism r (Y2 j,Y2(j + &1)) (e2 j) /\
             module_homomorphism r (Y3 j,Y3(j + &1)) (e3 j)) /\
        (!j x. x IN group_carrier(FST(Y1 j))
               ==> e1 (j + &1) (e1 j x) = group_id(FST(Y1(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(Y2 j))
               ==> e2 (j + &1) (e2 j x) = group_id(FST(Y2(j + &1 + &1)))) /\
        (!j x. x IN group_carrier(FST(Y3 j))
               ==> e3 (j + &1) (e3 j x) = group_id(FST(Y3(j + &1 + &1)))) /\
        (!j. short_exact_module_sequence r (Y1 j,Y2 j,Y3 j) (u' j,v' j)) /\
        (!j x. x IN group_carrier(FST(Y1 j))
               ==> u' (j + &1) (e1 j x) = e2 j (u' j x)) /\
        (!j x. x IN group_carrier(FST(Y2 j))
               ==> v' (j + &1) (e2 j x) = e3 j (v' j x)) /\
        (!j. module_homomorphism r (X1 j,Y1 j) (f1 j) /\
             module_homomorphism r (X2 j,Y2 j) (f2 j) /\
             module_homomorphism r (X3 j,Y3 j) (f3 j)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> f1 (j + &1) (d1 j x) = e1 j (f1 j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> f2 (j + &1) (d2 j x) = e2 j (f2 j x)) /\
        (!j x. x IN group_carrier(FST(X3 j))
               ==> f3 (j + &1) (d3 j x) = e3 j (f3 j x)) /\
        (!j x. x IN group_carrier(FST(X1 j))
               ==> f2 j (u j x) = u' j (f1 j x)) /\
        (!j x. x IN group_carrier(FST(X2 j))
               ==> f3 j (v j x) = v' j (f2 j x)) /\
        (!j. H1 j =
             quotient_module
              (subgroup_generated (FST(X1 j))
                 (group_kernel (FST(X1 j),FST(X1(j + &1))) (d1 j)),SND(X1 j))
              (group_image (FST(X1(j - &1)),FST(X1 j)) (d1(j - &1)))) /\
        (!j. H3 j =
             quotient_module
              (subgroup_generated (FST(X3 j))
                 (group_kernel (FST(X3 j),FST(X3(j + &1))) (d3 j)),SND(X3 j))
              (group_image (FST(X3(j - &1)),FST(X3 j)) (d3(j - &1)))) /\
        (!j. J1 j =
             quotient_module
              (subgroup_generated (FST(Y1 j))
                 (group_kernel (FST(Y1 j),FST(Y1(j + &1))) (e1 j)),SND(Y1 j))
              (group_image (FST(Y1(j - &1)),FST(Y1 j)) (e1(j - &1)))) /\
        (!j. J3 j =
             quotient_module
              (subgroup_generated (FST(Y3 j))
                 (group_kernel (FST(Y3 j),FST(Y3(j + &1))) (e3 j)),SND(Y3 j))
              (group_image (FST(Y3(j - &1)),FST(Y3 j)) (e3(j - &1)))) /\
        x IN group_carrier(FST(H3 k))
        ==> (@y. y IN group_carrier(FST(J1 (k + &1))) /\
                 f1 (k + &1) (@c. c IN
                                  (@y. y IN group_carrier(FST(H1(k + &1))) /\
                 ?a b. a IN y /\
                       b IN group_carrier(FST(X2 k)) /\
                       v k b =
                       (@z. z IN x) /\
                       u (k + &1) a = d2 k b)) IN y) =
            (@y. y IN group_carrier(FST(J1(k + &1))) /\
                 ?a b. a IN y /\
                       b IN group_carrier(FST(Y2 k)) /\
                       v' k b =
                       (@z. z IN (@y. y IN group_carrier(FST(J3 k)) /\
                 f3 k (@c. c IN x) IN y)) /\
                       u' (k + &1) a = e2 k b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `X3:int->D group#(A->D->D)`; `d3:int->D->D`;
    `H3:int->(D->bool)group#(A->(D->bool)->D->bool)`;
    `Y3:int->Q group#(A->Q->Q)`; `e3:int->Q->Q`;
    `J3:int->(Q->bool)group#(A->(Q->bool)->Q->bool)`; `f3:int->D->Q`; `k:int`]
   MODULE_COMPLEX_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in3" o BETA_RULE o
                              MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "rep3")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `X1:int->B group#(A->B->B)`; `d1:int->B->B`;
    `H1:int->(B->bool)group#(A->(B->bool)->B->bool)`;
    `Y1:int->E group#(A->E->E)`; `e1:int->E->E`;
    `J1:int->(E->bool)group#(A->(E->bool)->E->bool)`; `f1:int->B->E`;
    `(k:int) + &1`] MODULE_COMPLEX_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in1" o BETA_RULE o
                              MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "rep1")) THEN
  MP_TAC(SPEC_ALL MODULE_COMPLEX_CONNECTING_MAP) THEN
    REWRITE_TAC[FORALL_AND_THM] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inX" o BETA_RULE o
                              MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "repX")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `Y1:int->E group#(A->E->E)`; `e1:int->E->E`;
    `Y2:int->F group#(A->F->F)`; `e2:int->F->F`; `Y3:int->Q group#(A->Q->Q)`;
    `e3:int->Q->Q`; `u':int->E->F`; `v':int->F->Q`;
    `J1:int->(E->bool)group#(A->(E->bool)->E->bool)`;
    `J3:int->(Q->bool)group#(A->(Q->bool)->Q->bool)`; `k:int`]
   MODULE_COMPLEX_CONNECTING_MAP) THEN
    REWRITE_TAC[FORALL_AND_THM] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inY" o BETA_RULE o
                              MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "repY")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `X3:int->D group#(A->D->D)`; `d3:int->D->D`;
    `H3:int->(D->bool)group#(A->(D->bool)->D->bool)`; `k:int`]
   MODULE_COMPLEX_CLASS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sel3")
               (CONJUNCTS_THEN2 (LABEL_TAC "ker3") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `Y1:int->E group#(A->E->E)`; `e1:int->E->E`;
    `J1:int->(E->bool)group#(A->(E->bool)->E->bool)`; `(k:int) + &1`]
   MODULE_COMPLEX_CLASS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eqJ1" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
    `(@z:D. z IN x) IN group_carrier(FST((X3:int->D group#(A->D->D)) k)) /\
                (d3:int->D->D) k (@z:D. z IN x) = group_id(FST(X3(k + &1)))`
                  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `X1:int->B group#(A->B->B)`; `d1:int->B->B`;
    `X2:int->C group#(A->C->C)`; `d2:int->C->C`; `X3:int->D group#(A->D->D)`;
    `d3:int->D->D`; `u:int->B->C`; `v:int->C->D`; `k:int`; `@z:D. z IN x`]
   MODULE_COMPLEX_CONNECTING_LIFT) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `(a:B) IN (@y. y IN group_carrier(FST((H1:int->(B->bool)group#
                       (A->(B->bool)->B->bool))(k + &1))) /\
                 ?a b. a IN y /\
                       b IN group_carrier(FST((X2:int->C group#(A->C->C)) k)) /\
                       (v:int->C->D) k b =
                       (@z. z IN (x:D->bool)) /\
                       (u:int->B->C) (k + &1) a = (d2:int->C->C) k b)`
                         ASSUME_TAC THENL
   [USE_THEN "repX" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f1:int->B->E) (k + &1) a IN
                (@y. y IN group_carrier(FST((J1:int->(E->bool)group#
                       (A->(E->bool)->E->bool))(k + &1))) /\
                 ?a b. a IN y /\
                       b IN group_carrier(FST((Y2:int->F group#(A->F->F)) k)) /\
                       (v':int->F->Q) k b =
                       (@z. z IN (@y. y IN
                                      group_carrier(FST((J3:int->(Q->bool)group#
                       (A->(Q->bool)->Q->bool)) k)) /\
                 (f3:int->D->Q) k (@c. c IN (x:D->bool)) IN y)) /\
                       (u':int->E->F) (k + &1) a = (e2:int->F->F) k b)`
                         ASSUME_TAC THENL
   [USE_THEN "repY" MATCH_MP_TAC THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction and corestriction against the induced and connecting maps.    *)
(* ------------------------------------------------------------------------- *)

(* A G-module homomorphism u commutes with the transfer                      *)
(* (GROUP_TATE_TRANSFER_COCHAIN_MAP) and with the corestriction formula      *)
(* (GROUP_TATE_CORESTRICTION_COCHAIN_MAP), hence with the restriction and    *)
(* corestriction maps of cochains in every degree                            *)
(* (GROUP_TATE_RESTRICTION_FAMILY_COCHAIN_MAP,                               *)
(* GROUP_TATE_CORESTRICTION_FAMILY_COCHAIN_MAP). So restriction and          *)
(* corestriction on Hhat^k commute with the induced maps                     *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION_MAP,                                   *)
(* GROUP_TATE_COHOMOLOGY_CORESTRICTION_MAP) and, by                          *)
(* MODULE_COMPLEX_CONNECTING_NATURAL with the restriction and corestriction  *)
(* chain maps, with the connecting maps                                      *)
(* (GROUP_TATE_COHOMOLOGY_RESTRICTION_CONNECTING,                            *)
(* GROUP_TATE_COHOMOLOGY_CORESTRICTION_CONNECTING).                          *)

let GROUP_TATE_TRANSFER_COCHAIN_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u m c (w:num->K).
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        h subgroup_of G /\ group_module_homomorphism r G (M,N) (act,act') u /\
        c IN group_carrier(FST(group_cochains G M m)) /\
        (!i. i < m ==> w i IN h)
        ==> group_sum (FST(N:C group#(A->C->C)))
              {X:num->K->bool |
               (!i. i <= m ==> X i IN
                    {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
                    (!i. m < i ==> X i = {})}
                      (\X. (act':K->C->C) (group_inv G (@g. g IN X 0))
                             ((group_cochain_map G m (u:B->C) (c:(num->K)->B))
                                (\i. group_mul G (@g. g IN X i)
                                       (group_mul G (w i)
                                          (group_inv G
                                            (@g. g IN X(SUC i))))))) =
            (u:B->C) (group_sum (FST(M:B group#(A->B->B)))
                        {X:num->K->bool |
                         (!i. i <= m ==> X i IN
                              {left_coset G g h |g| g IN
                               group_carrier (G:K group)}) /\
                               (!i. m < i ==> X i = {})}
                                 (\X. (act:K->B->B) (group_inv G (@g. g IN X 0))
                                        ((c:(num->K)->B)
                                           (\i. group_mul G (@g. g IN X i)
                                                (group_mul G (w i)
                                                (group_inv G
                                                (@g. g IN X(SUC i))))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION
           (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP
           (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  DISCH_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP
           (ASSUME `group_module r G (N:C group#(A->C->C))
                      (act':K->C->C)`)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "rep" o
    MATCH_MP GROUP_COSET_TUPLES_REPRESENTATIVE) THEN
  SUBGOAL_THEN
    `!X. X IN {X:num->K->bool |
               (!i. i <= m ==> X i IN
                    {left_coset G g h |g| g IN group_carrier (G:K group)}) /\
                    (!i. m < i ==> X i = {})}
                    ==> (\i. group_mul G (@g. g IN X i)
                               (group_mul G ((w:num->K) i)
                                  (group_inv G (@g. g IN X(SUC i))))) IN
                                  group_tuples G m` (LABEL_TAC "tup") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN TATE_TR_MEM_TAC `m:num`;
    ALL_TAC] THEN
  UNDISCH_TAC `(c:(num->K)->B) IN
               group_carrier(FST(group_cochains G
                                   (M:B group#(A->B->B)) m))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 (LABEL_TAC "cv") (K ALL_TAC))) THEN
  UNDISCH_TAC `group_module_homomorphism r G
                 (M:B group#(A->B->B),N:C group#(A->C->C))
                   (act:K->B->B,act':K->C->C) (u:B->C)` THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (ASSUME_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
                  (LABEL_TAC "uact")) THEN
  W(fun (_,gl) -> let rr = rand(rand gl) in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `FST(N:C group#(A->C->C))`;
                    `u:B->C`; rand(rator rr); rand rr]
                   GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_COSET_TUPLES] THEN X_GEN_TAC `X:num->K->bool` THEN
    DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [TATE_TR_MEM_TAC `m:num`;
      ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:num->K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
    `(\i. group_mul G (@g. g IN X i)
            (group_mul G ((w:num->K) i) (group_inv G (@g. g IN X(SUC i))))) IN
            group_tuples G m` ASSUME_TAC THENL
   [USE_THEN "tup" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[group_cochain_map; RESTRICTION] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "uact" MATCH_MP_TAC THEN CONJ_TAC THENL
   [TATE_TR_MEM_TAC `m:num`;
    USE_THEN "cv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let GROUP_TATE_CORESTRICTION_COCHAIN_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u n c (t:num->K).
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        h subgroup_of G /\ group_module_homomorphism r G (M,N) (act,act') u /\
        c IN group_carrier(FST(group_cochains (subgroup_generated G h) M n)) /\
        t IN group_tuples G n
        ==> group_sum (FST(N:C group#(A->C->C)))
              {left_coset G g h |g| g IN group_carrier (G:K group)}
                (\X. (act':K->C->C)
                       (@g:K. g IN left_coset G
                                (group_tuple_product G n (t:num->K)) X)
                                  ((group_cochain_map (subgroup_generated G h) n
                                      (u:B->C) (c:(num->K)->B))
                                        (\i. group_transfer_element G
                                            ((t:num->K) i)
                                            (left_coset G
                                            (group_tuple_product G (n - SUC i)
                                            (\j. (t:num->K)(SUC i + j))) X)))) =
            (u:B->C) (group_sum (FST(M:B group#(A->B->B)))
                        {left_coset G g h |g| g IN group_carrier (G:K group)}
                          (\X. (act:K->B->B)
                                 (@g:K. g IN left_coset G
                                          (group_tuple_product G n (t:num->K))
                                            X) ((c:(num->K)->B)
                                                (\i. group_transfer_element G
                                                ((t:num->K) i)
                                                (left_coset G
                                                (group_tuple_product G
                                                (n - SUC i) (\j.
                                                (t:num->K)(SUC i + j))) X)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION
           (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP
           (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  DISCH_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP
           (ASSUME `group_module r G (N:C group#(A->C->C))
                      (act':K->C->C)`)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)} ==> (\i.
    group_transfer_element G ((t:num->K) i) (left_coset G (group_tuple_product
    G (n - SUC i) (\j. (t:num->K)(SUC i + j))) X)) IN group_tuples
    (subgroup_generated G h) n /\ (@g:K. g IN left_coset G
    (group_tuple_product G n (t:num->K)) X) IN group_carrier G`
  (LABEL_TAC "facts") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_TATE_TRANSFER_TUPLE];
      ASM_SMT_TAC[GROUP_TRANSFER_ELEMENT; GROUP_TUPLE_PRODUCT; IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  UNDISCH_TAC `(c:(num->K)->B) IN
               group_carrier(FST(group_cochains (subgroup_generated G h)
                                   (M:B group#(A->B->B)) n))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 (LABEL_TAC "cv") (K ALL_TAC))) THEN
  UNDISCH_TAC `group_module_homomorphism r G
                 (M:B group#(A->B->B),N:C group#(A->C->C))
                   (act:K->B->B,act':K->C->C) (u:B->C)` THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (ASSUME_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
                  (LABEL_TAC "uact")) THEN
  W(fun (_,gl) -> let rr = rand(rand gl) in
     MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                    `FST(N:C group#(A->C->C))`;
                    `u:B->C`; rand(rator rr); rand rr]
                   GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM; group_cochain_map; RESTRICTION]);;

let GROUP_TATE_RESTRICTION_FAMILY_COCHAIN_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u
     (RESM:int->((num->K)->B)->(num->K)->B)
       (RESN:int->((num->K)->C)->(num->K)->C) (deg:int->num).
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        h subgroup_of G /\ group_module_homomorphism r G (M,N) (act,act') u /\
        (!j. deg j = if &0 <= j then num_of_int j else num_of_int(--j - &1)) /\
        (!j (c:(num->K)->B). RESM j c = if &0 <=
                             j then RESTRICTION
                               (group_tuples
                                  (subgroup_generated (G:K group) (h:K->bool))
                                    (num_of_int j)) c else let m =
                                    num_of_int(--j - &1) in RESTRICTION
                                      (group_tuples
                                         (subgroup_generated (G:K group)
                                            (h:K->bool)) m)
                                            (\w. group_sum
                                            (FST(M:B group#(A->B->B)))
                                            {X:num->K->bool |
                                            (!i. i <= m ==> X i IN
                                            {left_coset G g h |g| g IN
                                            group_carrier (G:K group)}) /\
                                            (!i. m < i ==> X i = {})}
                                            (\X. (act:K->B->B)
                                            (group_inv G (@g. g IN X 0))
                                            (c (\i. group_mul G (@g. g IN X i)
                                            (group_mul G (w i)
                                            (group_inv G
                                            (@g. g IN X(SUC i))))))))) /\
        (!j (c:(num->K)->C). RESN j c = if &0 <=
                             j then RESTRICTION
                               (group_tuples
                                  (subgroup_generated (G:K group) (h:K->bool))
                                    (num_of_int j)) c else let m =
                                    num_of_int(--j - &1) in RESTRICTION
                                      (group_tuples
                                         (subgroup_generated (G:K group)
                                            (h:K->bool)) m)
                                            (\w. group_sum
                                            (FST(N:C group#(A->C->C)))
                                            {X:num->K->bool |
                                            (!i. i <= m ==> X i IN
                                            {left_coset G g h |g| g IN
                                            group_carrier (G:K group)}) /\
                                            (!i. m < i ==> X i = {})}
                                            (\X. (act':K->C->C)
                                            (group_inv G (@g. g IN X 0))
                                            (c (\i. group_mul G (@g. g IN X i)
                                            (group_mul G (w i)
                                            (group_inv G
                                            (@g. g IN X(SUC i)))))))))
        ==> !j c. c IN group_carrier(FST(group_cochains G M (deg j)))
                  ==> RESN j (group_cochain_map G (deg j) u c) =
                      group_cochain_map (subgroup_generated G h) (deg j) u
                        (RESM j c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "deg")
    (CONJUNCTS_THEN2 (LABEL_TAC "RESM") (LABEL_TAC "RESN")))))))) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "RESM" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "RESN" (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(c:(num->K)->B) IN
               group_carrier(FST(group_cochains G (M:B group#(A->B->B))
                                   (deg(j:int))))` THEN
  USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THENL
   [REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
    ASM_SMT_TAC[RESTRICTION; SUBGROUP_OF_IMP_SUBSET; IN_GROUP_TUPLES;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    GEN_REWRITE_TAC RAND_CONV [group_cochain_map] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RESTRICTION] THEN
    REWRITE_TAC[ASSUME
                  `(w:num->K) IN group_tuples (subgroup_generated G h)
                     (num_of_int(--j - &1))`] THEN
    MATCH_MP_TAC GROUP_TATE_TRANSFER_COCHAIN_MAP THEN
    EXISTS_TAC `r:A ring` THEN ASM_SMT_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let GROUP_TATE_CORESTRICTION_FAMILY_COCHAIN_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u
     (CORM:int->((num->K)->B)->(num->K)->B)
       (CORN:int->((num->K)->C)->(num->K)->C) (deg:int->num).
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        h subgroup_of G /\ group_module_homomorphism r G (M,N) (act,act') u /\
        (!j. deg j = if &0 <= j then num_of_int j else num_of_int(--j - &1)) /\
        (!j (c:(num->K)->B). CORM j c = if &0 <= j then let n =
                             num_of_int j in RESTRICTION (group_tuples G n)
                               (\t. group_sum (FST(M:B group#(A->B->B)))
                                      {left_coset G g h |g| g IN
                                       group_carrier (G:K group)}
                                         (\X. (act:K->B->B)
                                            (@g. g IN left_coset G
                                            (group_tuple_product G n t) X)
                                            (c (\i. group_transfer_element G
                                            (t i) (left_coset G
                                            (group_tuple_product G (n - SUC i)
                                            (\j. t(SUC i + j))) X))))) else let
                                            m = num_of_int(--j - &1) in
                                            RESTRICTION (group_tuples G m)
                                            (\t. if t IN
                                            group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) m then c t else
                                            group_id(FST(M:B
                                            group#(A->B->B))))) /\
        (!j (c:(num->K)->C). CORN j c = if &0 <= j then let n =
                             num_of_int j in RESTRICTION (group_tuples G n)
                               (\t. group_sum (FST(N:C group#(A->C->C)))
                                      {left_coset G g h |g| g IN
                                       group_carrier (G:K group)}
                                         (\X. (act':K->C->C)
                                            (@g. g IN left_coset G
                                            (group_tuple_product G n t) X)
                                            (c (\i. group_transfer_element G
                                            (t i) (left_coset G
                                            (group_tuple_product G (n - SUC i)
                                            (\j. t(SUC i + j))) X))))) else let
                                            m = num_of_int(--j - &1) in
                                            RESTRICTION (group_tuples G m)
                                            (\t. if t IN
                                            group_tuples
                                            (subgroup_generated (G:K group)
                                            (h:K->bool)) m then c t else
                                            group_id(FST(N:C group#(A->C->C)))))
        ==> !j c. c IN
                  group_carrier(FST(group_cochains (subgroup_generated G h)
                                      M (deg j)))
                  ==> CORN j (group_cochain_map (subgroup_generated G h)
                                (deg j) u c) =
                      group_cochain_map G (deg j) u (CORM j c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "deg")
    (CONJUNCTS_THEN2 (LABEL_TAC "CORM") (LABEL_TAC "CORN")))))))) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "CORM" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "CORN" (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(c:(num->K)->B) IN
               group_carrier(FST(group_cochains (subgroup_generated G h)
                                   (M:B group#(A->B->B)) (deg(j:int))))` THEN
  USE_THEN "deg" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [group_cochain_map] THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; GROUP_TATE_CORESTRICTION_COCHAIN_MAP];
    REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
    ASM_SMT_TAC[RESTRICTION; group_module_homomorphism;
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN; group_homomorphism]]);;

let GROUP_TATE_COHOMOLOGY_RESTRICTION_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u k x.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        h subgroup_of G /\ group_module_homomorphism r G (M,N) (act,act') u /\
        x IN group_carrier(FST(group_tate_cohomology (G:K group) M act k))
        ==> group_tate_cohomology_restriction G h N act' k
              (group_tate_cohomology_map (G:K group) N act' k u x) =
            group_tate_cohomology_map
              (subgroup_generated (G:K group) (h:K->bool)) N act' k u
                (group_tate_cohomology_restriction G h M act k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated (G:K group) (h:K->bool)) (M:B
     group#(A->B->B)) (act:K->B->B) /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) (N:C
     group#(A->C->C)) (act':K->C->C) /\
    FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool))) /\
    group_module_homomorphism r (subgroup_generated (G:K group) (h:K->bool))
     (M,N) (act,act') (u:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED;
     GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incS" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repS")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `N:C group#(A->C->C)`;
    `act':K->C->C`; `u:B->C`; `k:int`] GROUP_TATE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incD" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repD")) THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  TATE_NAMES_TAC "'" [`N:C group#(A->C->C)`; `act':K->C->C`] THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incRM" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repRM")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
    `h:K->bool`; `k:int`] GROUP_TATE_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incRN" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repRN")) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ANTS_TAC THENL
  [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(LABEL_TAC "selM" o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `N:C group#(A->C->C)`; `act':K->C->C`; `k:int`]
   GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ANTS_TAC THENL
  [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(LABEL_TAC "eqN" o CONJUNCT2)] THEN
  SUBGOAL_THEN `(@c:(num->K)->B. c IN x) IN x` ASSUME_TAC THENL
   [USE_THEN "selM" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `k:int`;
    `x:((num->K)->B)->bool`; `@c:(num->K)->B. c IN x`]
   GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`;
    `(RES:K group->(K->bool)->int->((num->K)->B)->(num->K)->B) G h`;
    `(RES':K group->(K->bool)->int->((num->K)->C)->(num->K)->C) G h`;
    `\j:int. if &0 <= j then num_of_int j else num_of_int(--j - &1)`]
   GROUP_TATE_RESTRICTION_FAMILY_COCHAIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let GROUP_TATE_COHOMOLOGY_CORESTRICTION_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u k x.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        h subgroup_of G /\ group_module_homomorphism r G (M,N) (act,act') u /\
        x IN group_carrier(FST(group_tate_cohomology
                                 (subgroup_generated (G:K group) (h:K->bool)) M
                                   act k))
        ==> group_tate_cohomology_corestriction G h N act' k
              (group_tate_cohomology_map
                 (subgroup_generated (G:K group) (h:K->bool)) N act' k u x) =
            group_tate_cohomology_map (G:K group) N act' k u
              (group_tate_cohomology_corestriction G h M act k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated (G:K group) (h:K->bool)) (M:B
     group#(A->B->B)) (act:K->B->B) /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) (N:C
     group#(A->C->C)) (act':K->C->C) /\
    FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool))) /\
    group_module_homomorphism r (subgroup_generated (G:K group) (h:K->bool))
     (M,N) (act,act') (u:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED;
     GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `N:C group#(A->C->C)`;
    `act':K->C->C`; `u:B->C`; `k:int`] GROUP_TATE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incS" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repS")) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incD" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repD")) THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  TATE_NAMES_TAC "'" [`N:C group#(A->C->C)`; `act':K->C->C`] THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_CORESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incRM" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repRM")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
    `h:K->bool`; `k:int`] GROUP_TATE_COHOMOLOGY_CORESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "incRN" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                 (LABEL_TAC "repRN")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `k:int`]
   GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ANTS_TAC THENL
  [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(LABEL_TAC "selM" o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`; `k:int`]
   GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ANTS_TAC THENL
  [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(LABEL_TAC "eqN" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `N:C group#(A->C->C)`; `act':K->C->C`; `u:B->C`;
    `(COR:K group->(K->bool)->int->((num->K)->B)->(num->K)->B) G h`;
    `(COR':K group->(K->bool)->int->((num->K)->C)->(num->K)->C) G h`;
    `\j:int. if &0 <= j then num_of_int j else num_of_int(--j - &1)`]
   GROUP_TATE_CORESTRICTION_FAMILY_COCHAIN_MAP) THEN
  ASM_SMT_TAC[GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN]);;

let GROUP_TATE_COHOMOLOGY_RESTRICTION_CONNECTING = prove
 (`!r G h (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C)
     (M3:D group#(A->D->D)) (act3:K->D->D) u v k x.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\ FINITE(group_carrier G) /\
        h subgroup_of G /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        x IN group_carrier(FST(group_tate_cohomology (G:K group) M3 act3 k))
        ==> group_tate_cohomology_restriction G h M1 act1 (k + &1)
             (group_tate_connecting_map (G:K group) (M1,M2) (act1,act2)
                (u,v) k x) =
            group_tate_connecting_map
              (subgroup_generated (G:K group) (h:K->bool)) (M1,M2)
                (act1,act2) (u,v) k
             (group_tate_cohomology_restriction G h M3 act3 k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (M1:B group#(A->B->B)) /\ module r (M2:C group#(A->C->C)) /\
    module r (M3:D group#(A->D->D)) /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) M1 act1 /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) M2 act2 /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) M3 act3 /\
    FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool))) /\
    group_module_homomorphism r (subgroup_generated (G:K group) (h:K->bool))
     (M1,M2) (act1,act2) (u:B->C) /\
    group_module_homomorphism r (subgroup_generated (G:K group) (h:K->bool))
     (M2,M3) (act2,act3) (v:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED;
     GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED; GROUP_MODULE_IMP_MODULE];
    ALL_TAC] THEN
  TATE_SES_FACTS_TAC
   [`G:K group`; `subgroup_generated (G:K group) (h:K->bool)`] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_RESTRICTION_CHAIN_MAP)
   [[`r:A ring`; `G:K group`; `h:K->bool`; `M1:B group#(A->B->B)`;
     `act1:K->B->B`];
    [`r:A ring`; `G:K group`; `h:K->bool`; `M2:C group#(A->C->C)`;
     `act2:K->C->C`];
    [`r:A ring`; `G:K group`; `h:K->bool`; `M3:D group#(A->D->D)`;
     `act3:K->D->D`]] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_RESTRICTION_FAMILY_COCHAIN_MAP)
   [[`r:A ring`; `G:K group`; `h:K->bool`; `M1:B group#(A->B->B)`;
     `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`];
    [`r:A ring`; `G:K group`; `h:K->bool`; `M2:C group#(A->C->C)`;
     `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`]] THEN
  MP_TAC(ISPECL
   (`r:A ring` :: TATE_SES_TERMS `G:K group` @
    TATE_SES_TERMS `subgroup_generated (G:K group) (h:K->bool)` @
   [`(RES1:K group->(K->bool)->int->((num->K)->B)->(num->K)->B) G h`;
    `(RES2:K group->(K->bool)->int->((num->K)->C)->(num->K)->C) G h`;
    `(RES3:K group->(K->bool)->int->((num->K)->D)->(num->K)->D) G h`;
    `\j:int. group_tate_cohomology (G:K group) (M1:B group#(A->B->B))
       (act1:K->B->B) j`;
    `\j:int. group_tate_cohomology (G:K group) (M3:D group#(A->D->D))
       (act3:K->D->D) j`;
    `\j:int. group_tate_cohomology (subgroup_generated (G:K group) (h:K->bool))
       (M1:B group#(A->B->B)) (act1:K->B->B) j`;
    `\j:int. group_tate_cohomology (subgroup_generated (G:K group) (h:K->bool))
       (M3:D group#(A->D->D)) (act3:K->D->D) j`;
    `k:int`; `x:((num->K)->D)->bool`])
   MODULE_COMPLEX_CONNECTING_NATURAL) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; SHORT_EXACT_GROUP_COCHAINS] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    ASM_SIMP_TAC[group_tate_cohomology_restriction; group_tate_connecting_map; LET_DEF;
      LET_END_DEF]]);;

let GROUP_TATE_COHOMOLOGY_CORESTRICTION_CONNECTING = prove
 (`!r G h (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C)
     (M3:D group#(A->D->D)) (act3:K->D->D) u v k x.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\ FINITE(group_carrier G) /\
        h subgroup_of G /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        x IN group_carrier(FST(group_tate_cohomology
                                 (subgroup_generated (G:K group) (h:K->bool))
                                   M3 act3 k))
        ==> group_tate_cohomology_corestriction G h M1 act1 (k + &1)
             (group_tate_connecting_map
                (subgroup_generated (G:K group) (h:K->bool)) (M1,M2) (act1,act2)
                  (u,v) k x) =
            group_tate_connecting_map (G:K group) (M1,M2) (act1,act2) (u,v) k
             (group_tate_cohomology_corestriction G h M3 act3 k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (M1:B group#(A->B->B)) /\ module r (M2:C group#(A->C->C)) /\
    module r (M3:D group#(A->D->D)) /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) M1 act1 /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) M2 act2 /\
    group_module r (subgroup_generated (G:K group) (h:K->bool)) M3 act3 /\
    FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool))) /\
    group_module_homomorphism r (subgroup_generated (G:K group) (h:K->bool))
     (M1,M2) (act1,act2) (u:B->C) /\
    group_module_homomorphism r (subgroup_generated (G:K group) (h:K->bool))
     (M2,M3) (act2,act3) (v:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED;
     GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED; GROUP_MODULE_IMP_MODULE];
    ALL_TAC] THEN
  TATE_SES_FACTS_TAC
   [`G:K group`; `subgroup_generated (G:K group) (h:K->bool)`] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_CORESTRICTION_CHAIN_MAP)
   [[`r:A ring`; `G:K group`; `h:K->bool`; `M1:B group#(A->B->B)`;
     `act1:K->B->B`];
    [`r:A ring`; `G:K group`; `h:K->bool`; `M2:C group#(A->C->C)`;
     `act2:K->C->C`];
    [`r:A ring`; `G:K group`; `h:K->bool`; `M3:D group#(A->D->D)`;
     `act3:K->D->D`]] THEN
  MAP_EVERY (TATE_FACT_TAC GROUP_TATE_CORESTRICTION_FAMILY_COCHAIN_MAP)
   [[`r:A ring`; `G:K group`; `h:K->bool`; `M1:B group#(A->B->B)`;
     `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`];
    [`r:A ring`; `G:K group`; `h:K->bool`; `M2:C group#(A->C->C)`;
     `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`]] THEN
  MP_TAC(ISPECL
   (`r:A ring` :: TATE_SES_TERMS `subgroup_generated (G:K group) (h:K->bool)` @
    TATE_SES_TERMS `G:K group` @
   [`(COR1:K group->(K->bool)->int->((num->K)->B)->(num->K)->B) G h`;
    `(COR2:K group->(K->bool)->int->((num->K)->C)->(num->K)->C) G h`;
    `(COR3:K group->(K->bool)->int->((num->K)->D)->(num->K)->D) G h`;
    `\j:int. group_tate_cohomology (subgroup_generated (G:K group) (h:K->bool))
       (M1:B group#(A->B->B)) (act1:K->B->B) j`;
    `\j:int. group_tate_cohomology (subgroup_generated (G:K group) (h:K->bool))
       (M3:D group#(A->D->D)) (act3:K->D->D) j`;
    `\j:int. group_tate_cohomology (G:K group) (M1:B group#(A->B->B))
       (act1:K->B->B) j`;
    `\j:int. group_tate_cohomology (G:K group) (M3:D group#(A->D->D))
       (act3:K->D->D) j`;
    `k:int`; `x:((num->K)->D)->bool`])
   MODULE_COMPLEX_CONNECTING_NATURAL) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; SHORT_EXACT_GROUP_COCHAINS] THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF];
    BETA_TAC THEN
    TATE_UNFOLD_TAC THEN
    REWRITE_TAC[group_tate_cohomology_corestriction; group_tate_connecting_map;
                LET_DEF; LET_END_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms and the dimension-shift isomorphism.                         *)
(* ------------------------------------------------------------------------- *)

(* Maps that agree on the carrier induce the same map on Hhat^k              *)
(* (GROUP_TATE_COHOMOLOGY_MAP_EQ); a G-module isomorphism induces module     *)
(* isomorphisms of every Hhat^k (GROUP_TATE_COHOMOLOGY_MAP_ISOMORPHISM); and *)
(* for a short exact sequence whose middle term has trivial Hhat^k and       *)
(* Hhat^(k+1), the connecting map is a module isomorphism Hhat^k(M3) ~       *)
(* Hhat^(k+1)(M1) (GROUP_TATE_CONNECTING_MAP_ISOMORPHISM, from the long      *)
(* exact sequence and the Library's                                          *)
(* GROUP_EXACTNESS_ISOMORPHISM_EQ_TRIVIALITY).                               *)

let GROUP_TATE_COHOMOLOGY_MAP_EQ = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u u' k x.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        group_module_homomorphism r G (M,N) (act,act') u' /\
        (!y. y IN group_carrier(FST M) ==> u' y = u y) /\
        x IN group_carrier(FST(group_tate_cohomology G M act k))
        ==> group_tate_cohomology_map G N act' k u' x =
            group_tate_cohomology_map G N act' k u x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "inc" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "rep")) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`; `u':B->C`; `k:int`]
   GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (LABEL_TAC "inc'" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
                             (LABEL_TAC "rep'")) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "selM" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`; `k:int`]
   GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eqN" o CONJUNCT2) THEN
  SUBGOAL_THEN `(@c:(num->K)->B. c IN x) IN x` ASSUME_TAC THENL
   [USE_THEN "selM" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `k:int`;
    `x:((num->K)->B)->bool`; `@c:(num->K)->B. c IN x`]
   GROUP_TATE_COHOMOLOGY_CLASS_COCHAIN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
               (CONJUNCTS_THEN2 (LABEL_TAC "cv") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `group_cochain_map G (if &0 <= k then num_of_int k else num_of_int(--k - &1))
      (u':B->C)
      (@c:(num->K)->B. c IN x) =
    group_cochain_map G (if &0 <= k then num_of_int k else num_of_int(--k - &1))
      (u:B->C)
      (@c:(num->K)->B. c IN x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_cochain_map; RESTRICTION_EXTENSION];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let GROUP_TATE_COHOMOLOGY_MAP_ISOMORPHISM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u v k.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        group_module_homomorphism r G (N,M) (act',act) v /\
        (!x. x IN group_carrier(FST M) ==> v(u x) = x) /\
        (!y. y IN group_carrier(FST N) ==> u(v y) = y)
        ==> module_isomorphism r
             (group_tate_cohomology G M act k,group_tate_cohomology G N act' k)
             (group_tate_cohomology_map G N act' k u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `v:C->B`; `k:int`] GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `group_tate_cohomology_map (G:K group) (M:B group#(A->B->B)) (act:K->B->B) k
       (v:C->B)` THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_TATE_COHOMOLOGY_MAP_COMPOSE] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `M:B group#(A->B->B)`; `act:K->B->B`; `\y:B. y`; `(v:C->B) o (u:B->C)`;
      `k:int`; `x:((num->K)->B)->bool`] GROUP_TATE_COHOMOLOGY_MAP_EQ) THEN
    ASM_SMT_TAC[GROUP_MODULE_HOMOMORPHISM_ID; o_THM; GROUP_MODULE_HOMOMORPHISM_COMPOSE;
      GROUP_TATE_COHOMOLOGY_MAP_ID];
    X_GEN_TAC `y:((num->K)->C)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_TATE_COHOMOLOGY_MAP_COMPOSE] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
      `N:C group#(A->C->C)`; `act':K->C->C`; `\y:C. y`; `(u:B->C) o (v:C->B)`;
      `k:int`; `y:((num->K)->C)->bool`] GROUP_TATE_COHOMOLOGY_MAP_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID; o_THM; GROUP_MODULE_HOMOMORPHISM_COMPOSE];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_MAP_ID]]);;

let GROUP_TATE_CONNECTING_MAP_ISOMORPHISM = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v k.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\ FINITE(group_carrier G) /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        trivial_group(FST(group_tate_cohomology G M2 act2 k)) /\
        trivial_group(FST(group_tate_cohomology G M2 act2 (k + &1)))
        ==> module_isomorphism r
             (group_tate_cohomology G M3 act3 k,
              group_tate_cohomology G M1 act1 (k + &1))
             (group_tate_connecting_map G (M1,M2) (act1,act2) (u,v) k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:int`) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC `(k:int) + &1`) THEN
  REWRITE_TAC[module_exactness] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (group_tate_cohomology (G:K group) (M3:D group#(A->D->D))
                                    (act3:K->D->D) k)`
   (fun th -> REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM th])
  THENL
   [MATCH_MP_TAC MODULE_GROUP_TATE_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`group_tate_cohomology_map (G:K group) (M2:C group#(A->C->C)) (act2:K->C->C)
       k (u:B->C)`;
    `group_tate_cohomology_map (G:K group) (M3:D group#(A->D->D)) (act3:K->D->D)
       k (v:C->D)`;
    `group_tate_connecting_map (G:K group)
       (M1:B group#(A->B->B),M2:C group#(A->C->C))
       (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) k`;
    `group_tate_cohomology_map (G:K group) (M2:C group#(A->C->C)) (act2:K->C->C)
       ((k:int) + &1) (u:B->C)`;
    `group_tate_cohomology_map (G:K group) (M3:D group#(A->D->D)) (act3:K->D->D)
       ((k:int) + &1) (v:C->D)`;
    `FST(group_tate_cohomology (G:K group) (M1:B group#(A->B->B))
           (act1:K->B->B) k)`;
    `FST(group_tate_cohomology (G:K group) (M2:C group#(A->C->C))
           (act2:K->C->C) k)`;
    `FST(group_tate_cohomology (G:K group) (M3:D group#(A->D->D))
           (act3:K->D->D) k)`;
    `FST(group_tate_cohomology (G:K group) (M1:B group#(A->B->B)) (act1:K->B->B)
           ((k:int) + &1))`;
    `FST(group_tate_cohomology (G:K group) (M2:C group#(A->C->C)) (act2:K->C->C)
           ((k:int) + &1))`;
    `FST(group_tate_cohomology (G:K group) (M3:D group#(A->D->D)) (act3:K->D->D)
           ((k:int) + &1))`] GROUP_EXACTNESS_ISOMORPHISM_EQ_TRIVIALITY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[group_exactness; MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[trivial_homomorphism] THEN ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
    trivial_group; group_homomorphism; MODULE_HOMOMORPHISM_IN_CARRIER]);;


(* ------------------------------------------------------------------------- *)
(* Coinduced modules restricted to a subgroup.                               *)
(* ------------------------------------------------------------------------- *)

(* For h subgroup_of G with left cosets COS and representatives r(X) = @g. g *)
(* IN X (LEFT_COSET_TRANSVERSAL_FACTS), the restriction to H =               *)
(* subgroup_generated G h of group_coinduced G {1} M (\g x. x) is isomorphic *)
(* as an H-module to group_coinduced H {1} (product_module COS (\X. M)) (\g  *)
(* x. x): f |-> (y |-> (X |-> f(r(X) y))) is an H-module homomorphism and a  *)
(* module isomorphism, with inverse p |-> (x |-> p (r(x h)^-1 x) (x h))      *)
(* (GROUP_COINDUCED_RESTRICTION_ISOMORPHISM, in the form of                  *)
(* GROUP_MODULE_ISOMORPHIC_COPY; the action is right translation and the     *)
(* cosets are left cosets). Hence Hhat^k(H, Coind_1^G M) = 0 for every k     *)
(* (GROUP_TATE_COHOMOLOGY_COINDUCED_RESTRICTED).                             *)

let LEFT_COSET_TRANSVERSAL_FACTS = prove
 (`!G (h:K->bool).
        h subgroup_of G
        ==> (!X. X IN {left_coset G g h |g| g IN group_carrier G}
                 ==> (@g. g IN X) IN group_carrier G /\
                     X = left_coset G (@g. g IN X) h) /\
            (!x. x IN group_carrier G
                 ==> left_coset G x h IN
                     {left_coset G g h |g| g IN group_carrier G} /\
                     group_mul G (group_inv G (@g. g IN left_coset G x h)) x
                     IN h /\
                     group_mul G (@g. g IN left_coset G x h)
                       (group_mul G
                          (group_inv G (@g. g IN left_coset G x h)) x) = x) /\
            (!X y. X IN {left_coset G g h |g| g IN group_carrier G} /\ y IN h
                   ==> left_coset G (group_mul G (@g. g IN X) y) h = X /\
                       group_mul G (group_inv G (@g. g IN X))
                         (group_mul G (@g. g IN X) y) = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!X. X IN {left_coset G g h |g| g IN group_carrier G}
                    ==> (@g:K. g IN X) IN group_carrier G /\
                        X = left_coset G (@g. g IN X) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `g:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SMT_TAC[LEFT_COSET_REPRESENTATIVE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_LEFT_COSET; IN_LEFT_COSET_SELF;
      GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `X:K->bool`) THEN ASM_SMT_TAC[LEFT_COSET_EQ; GROUP_MUL;
      GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID]]);;

let GROUP_COINDUCED_RESTRICTION_ISOMORPHISM = prove
 (`!r G (h:K->bool) (M:B group#(A->B->B)).
        module r M /\ h subgroup_of G
        ==> group_module r (subgroup_generated G h)
             (group_coinduced G {group_id G} M (\g:K x:B. x))
             (group_coinduced_action G) /\
            group_module r (subgroup_generated G h)
             (group_coinduced (subgroup_generated G h)
                {group_id(subgroup_generated G h)}
                (product_module {left_coset G g h |g| g IN group_carrier G}
                                (\X:K->bool. M))
                (\g:K x:(K->bool)->B. x))
             (group_coinduced_action (subgroup_generated G h)) /\
            group_module_homomorphism r (subgroup_generated G h)
             (group_coinduced G {group_id G} M (\g:K x:B. x),
              group_coinduced (subgroup_generated G h)
                {group_id(subgroup_generated G h)}
                (product_module {left_coset G g h |g| g IN group_carrier G}
                                (\X:K->bool. M))
                (\g:K x:(K->bool)->B. x))
             (group_coinduced_action G,
              group_coinduced_action (subgroup_generated G h))
             (\f:K->B. RESTRICTION h
                (\y. RESTRICTION {left_coset G g h |g| g IN group_carrier G}
                       (\X. f (group_mul G (@g. g IN X) y)))) /\
            module_isomorphism r
             (group_coinduced G {group_id G} M (\g:K x:B. x),
              group_coinduced (subgroup_generated G h)
                {group_id(subgroup_generated G h)}
                (product_module {left_coset G g h |g| g IN group_carrier G}
                                (\X:K->bool. M))
                (\g:K x:(K->bool)->B. x))
             (\f:K->B. RESTRICTION h
                (\y. RESTRICTION {left_coset G g h |g| g IN group_carrier G}
                       (\X. f (group_mul G (@g. g IN X) y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(MATCH_MP LEFT_COSET_TRANSVERSAL_FACTS
           (ASSUME `(h:K->bool) subgroup_of G`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "T1")
               (CONJUNCTS_THEN2 (LABEL_TAC "T2") (LABEL_TAC "T3"))) THEN
  SUBGOAL_THEN
    `group_carrier(subgroup_generated (G:K group) (h:K->bool)) = h /\
     group_mul (subgroup_generated (G:K group) (h:K->bool)) = group_mul G /\
                group_id (subgroup_generated (G:K group) (h:K->bool)) =
                group_id G` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
    `module (r:A ring)
       (product_module {left_coset G g h |g| g IN group_carrier (G:K group)}
          (\X:K->bool. (M:B group#(A->B->B))))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_PRODUCT_MODULE]; ALL_TAC] THEN
  MP_TAC (TATE_COINDUCED_FACTS()) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "GMI") (CONJUNCTS_THEN2 (LABEL_TAC "CI")
    (CONJUNCTS_THEN2 (LABEL_TAC "IDI") (CONJUNCTS_THEN2 (LABEL_TAC "INVI")
    (CONJUNCTS_THEN2 (LABEL_TAC "MULI") (LABEL_TAC "SMI")))))) THEN
  MP_TAC (SPEC `subgroup_generated (G:K group) (h:K->bool)`
            (MATCH_MP GROUP_COINDUCED_TRIVIAL_SUBGROUP
               (ASSUME `module (r:A ring)
                          (product_module
                             {left_coset G g h |g| g IN
                              group_carrier (G:K group)}
                                (\X:K->bool. (M:B group#(A->B->B))))`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "GMJ") (CONJUNCTS_THEN2 (LABEL_TAC "CJ")
    (CONJUNCTS_THEN2 (LABEL_TAC "IDJ") (CONJUNCTS_THEN2 (LABEL_TAC "INVJ")
    (CONJUNCTS_THEN2 (LABEL_TAC "MULJ") (LABEL_TAC "SMJ")))))) THEN
  SUBGOAL_THEN
    `!c:(K->bool)->B. c IN group_carrier(FST(product_module {left_coset G g h
     |g| g IN group_carrier (G:K group)} (\X:K->bool. (M:B group#(A->B->B)))))
     <=> EXTENSIONAL {left_coset G g h |g| g IN group_carrier (G:K group)} c /\
     (!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)} ==> c X IN
     group_carrier(FST M))`
  (LABEL_TAC "CN") THENL
   [REWRITE_TAC[product_module; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `group_mul (FST(product_module {left_coset G g h |g| g IN group_carrier
     (G:K group)} (\X:K->bool. (M:B group#(A->B->B))))) = (\x y. RESTRICTION
     {left_coset G g h |g| g IN group_carrier (G:K group)} (\i. group_mul
     (FST(M:B group#(A->B->B))) (x i) (y i))) /\ SND(product_module {left_coset
     G g h |g| g IN group_carrier (G:K group)}
     (\X:K->bool. (M:B group#(A->B->B)))) = (\a x. RESTRICTION {left_coset G g
     h |g| g IN group_carrier (G:K group)}
     (\i. SND(M:B group#(A->B->B)) a (x i)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "MULN") (LABEL_TAC "SMN")) THENL
   [REWRITE_TAC[product_module; PRODUCT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
    `!X y. X IN {left_coset G g h |g| g IN group_carrier (G:K group)} /\ y IN h
     ==> group_mul G (@g:K. g IN X) y IN group_carrier G /\
                      (@g:K. g IN X) IN group_carrier G /\ y IN group_carrier G`
  (LABEL_TAC "RXY") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(@g:K. g IN X) IN group_carrier G /\ (y:K) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
      [USE_THEN "T1" (fun th -> ASM_SIMP_TAC[]); ASM SET_TAC[]]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN USE_THEN "GMI" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "GMJ" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' u v.
        group_module_homomorphism r G (M,N) (act,act') u /\
        group_module_homomorphism r G (N,M) (act',act) v /\
        (!x. x IN group_carrier(FST M) ==> v(u x) = x) /\
        (!y. y IN group_carrier(FST N) ==> u(v y) = y)
        ==> group_module_homomorphism r G (M,N) (act,act') u /\
            module_isomorphism r (M,N) u`,
    REWRITE_TAC[group_module_homomorphism; module_isomorphism;
                module_isomorphisms] THEN
    MESON_TAC[])) THEN
  EXISTS_TAC
   `(\p:K->(K->bool)->B. RESTRICTION (group_carrier (G:K group))
                     (\x. p (group_mul G
                               (group_inv G (@g. g IN left_coset G x h)) x)
                           (left_coset G x h)))` THEN
  REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                 GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["CI"; "CJ"; "CN"; "MULI"; "MULJ"; "MULN"; "SMI"; "SMJ"; "SMN"] THEN
  ASM_REWRITE_TAC[group_coinduced_action; RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]) THEN
    (SUBGOAL_THEN `group_mul G (x':K) g IN h` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `X:K->bool` THEN
  DISCH_TAC THEN
  USE_THEN "RXY" (MP_TAC o SPECL [`X:K->bool`; `x':K`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);
    (SUBGOAL_THEN `!x g:K. x IN group_carrier G /\ g IN h
                ==> left_coset G (group_mul G x g) h = left_coset G x h`
                      (LABEL_TAC "XG") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `group_mul G x (g:K)`; `x:K`]
     LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_RID] THEN
    ASM_SMT_TAC[IN_SUBGROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; module_homomorphism;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["CI"; "CJ"; "CN"; "MULI"; "MULJ"; "MULN"; "SMI"; "SMJ"; "SMN"] THEN
  ASM_REWRITE_TAC[group_coinduced_action; RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION]) THEN
    (USE_THEN "T2" (MP_TAC o SPEC `x':K`) THEN ANTS_TAC THENL
  [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "T1" (MP_TAC o SPEC `left_coset G (x':K) h`) THEN ANTS_TAC THENL
  [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]);
    (X_GEN_TAC `f:K->B` THEN USE_THEN "CI" (fun th -> REWRITE_TAC[th]) THEN
     STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
  REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[RESTRICTION];
    ASM_SMT_TAC[IN_EXTENSIONAL_UNDEFINED]]);
    (X_GEN_TAC `p:K->(K->bool)->B` THEN
     USE_THEN "CJ" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `y:K` THEN
  REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `X:K->bool` THEN
    REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THENL
     [USE_THEN "T3" (MP_TAC o SPECL [`X:K->bool`; `y:K`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "RXY" (MP_TAC o SPECL [`X:K->bool`; `y:K`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN
      SUBGOAL_THEN
        `EXTENSIONAL {left_coset G g h |g| g IN group_carrier (G:K group)}
           ((p:K->(K->bool)->B) y)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
                   ACCEPT_TAC(MATCH_MP IN_EXTENSIONAL_UNDEFINED
                                (CONJ (ONCE_REWRITE_RULE[GSYM IN] th)
        (ASSUME `~((X:K->bool) IN
                   {left_coset G g h |g| g IN group_carrier (G:K group)})`))))];
    ASM_SMT_TAC[IN_EXTENSIONAL_UNDEFINED]])]);;

let GROUP_TATE_COHOMOLOGY_COINDUCED_RESTRICTED = prove
 (`!r G (h:K->bool) (M:B group#(A->B->B)) k.
        module r M /\ FINITE(group_carrier G) /\ h subgroup_of G
        ==> trivial_group
             (FST(group_tate_cohomology (subgroup_generated G h)
                   (group_coinduced G {group_id G} M (\g:K x:B. x))
                   (group_coinduced_action G) k))`,
let tms =
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)`;
    `group_coinduced_action (G:K group):K->(K->B)->K->B`;
    `group_coinduced (subgroup_generated (G:K group) (h:K->bool))
       {group_id(subgroup_generated (G:K group) (h:K->bool))}
         (product_module {left_coset G g h |g| g IN group_carrier (G:K group)}
            (\X:K->bool. (M:B group#(A->B->B)))) (\g:K x:(K->bool)->B. x)`;
    `group_coinduced_action
       (subgroup_generated (G:K group)
          (h:K->bool)):K->(K->(K->bool)->B)->K->(K->bool)->B`;
    `(\f:K->B. RESTRICTION (h:K->bool)
                 (\y. RESTRICTION
                        {left_coset G g h |g| g IN group_carrier (G:K group)}
                          (\X. f (group_mul G (@g. g IN X) y))))`;
    `v:(K->(K->bool)->B)->K->B`] in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_COINDUCED_RESTRICTION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `FINITE(group_carrier(subgroup_generated (G:K group) (h:K->bool)))`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)`;
    `group_coinduced (subgroup_generated (G:K group) (h:K->bool))
       {group_id(subgroup_generated (G:K group) (h:K->bool))}
         (product_module {left_coset G g h |g| g IN group_carrier (G:K group)}
            (\X:K->bool. (M:B group#(A->B->B)))) (\g:K x:(K->bool)->B. x)`;
    `(\f:K->B. RESTRICTION (h:K->bool)
                 (\y. RESTRICTION
                        {left_coset G g h |g| g IN group_carrier (G:K group)}
                          (\X. f (group_mul G (@g. g IN X) y))))`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(K->(K->bool)->B)->K->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL tms GROUP_MODULE_HOMOMORPHISM_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL (tms @ [`k:int`])
    GROUP_TATE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[]
     (CONJ (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)
           (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th)))) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) (h:K->bool)`;
    `product_module {left_coset G g h |g| g IN group_carrier (G:K group)}
       (\X:K->bool. (M:B group#(A->B->B)))`;
    `k:int`] GROUP_TATE_COHOMOLOGY_COINDUCED) THEN
  ASM_SMT_TAC[ISOMORPHIC_GROUP_TRIVIALITY; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
    MODULE_PRODUCT_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The dimension shift down at every subgroup.                               *)
(* ------------------------------------------------------------------------- *)

(* eps f = sum_g g.f(g^-1) is a G-module map Coind_1^G M -> M, onto, and its *)
(* kernel KM = (subgroup_generated (FST I) (group_kernel (FST I,FST M)       *)
(* eps),SND I) is a G-module with 0 -> ker eps -> Coind_1^G M -> M -> 0      *)
(* short exact (GROUP_COINDUCED_AUGMENTATION), so that Hhat^k(H, M) ~        *)
(* Hhat^(k+1)(H, KM) at every subgroup H (GROUP_TATE_DIMENSION_SHIFT_DOWN).  *)
(* These statements and GROUP_TATE_CORESTRICTION_RESTRICTION_DOWN name eps   *)
(* and KM by equation hypotheses.                                            *)

let GROUP_COINDUCED_AUGMENTATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) eps KM.
        group_module r G M act /\ FINITE(group_carrier G) /\
        eps = (\f:K->B. group_sum (FST M) (group_carrier G)
                                  (\g. act g (f (group_inv G g)))) /\
        KM = (subgroup_generated
                (FST(group_coinduced G {group_id G} M (\g:K x:B. x)))
                (group_kernel
                   (FST(group_coinduced G {group_id G} M (\g:K x:B. x)),FST M)
                   eps),
              SND(group_coinduced G {group_id G} M (\g:K x:B. x)))
        ==> group_module_homomorphism r G
             (group_coinduced G {group_id G} M (\g:K x:B. x),M)
             (group_coinduced_action G,act) eps /\
            group_module r G KM (group_coinduced_action G) /\
            group_module_homomorphism r G
             (KM,group_coinduced G {group_id G} M (\g:K x:B. x))
             (group_coinduced_action G,group_coinduced_action G) (\x. x) /\
            short_exact_module_sequence r
             (KM,group_coinduced G {group_id G} M (\g:K x:B. x),M)
             ((\x. x),eps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION
           (ASSUME `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC (TATE_COINDUCED_FACTS()) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "GMI") (CONJUNCTS_THEN2 (LABEL_TAC "CI")
    (CONJUNCTS_THEN2 (LABEL_TAC "IDI") (CONJUNCTS_THEN2 (LABEL_TAC "INVI")
    (CONJUNCTS_THEN2 (LABEL_TAC "MULI") (LABEL_TAC "SMI")))))) THEN
  SUBGOAL_THEN
    `!f:K->B g. f IN
     group_carrier(FST(group_coinduced (G:K group) {group_id G}
                         (M:B group#(A->B->B)) (\g:K x:B. x))) /\
                         g IN group_carrier G
                ==> f g IN group_carrier(FST(M:B group#(A->B->B)))`
                      (LABEL_TAC "EV") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `!f:K->B. f IN
     group_carrier(FST(group_coinduced (G:K group) {group_id G}
                         (M:B group#(A->B->B)) (\g:K x:B. x)))
                ==> !g. g IN group_carrier G
                        ==> (act:K->B->B) g (f (group_inv G g)) IN
                            group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "TM") THENL
   [ASM_SMT_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module_homomorphism r G
     (group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
        (\g:K x:B. x),M)
     (group_coinduced_action G,(act:K->B->B))
     (\f:K->B. group_sum (FST(M:B group#(A->B->B))) (group_carrier (G:K group))
                 (\g. (act:K->B->B) g (f (group_inv G g))))`
  (LABEL_TAC "EH") THENL
   [REWRITE_TAC[group_module_homomorphism; module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
      FORALL_IN_IMAGE; GROUP_SUM] THEN REPEAT CONJ_TAC THENL
     [(MAP_EVERY X_GEN_TAC [`f:K->B`; `f':K->B`] THEN STRIP_TAC THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL (rand gl))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "MULI" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "EV" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]));
      (MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
    `SND(M:B group#(A->B->B)) a`; `group_carrier(G:K group)`;
    `\g:K. (act:K->B->B) g (f (group_inv G g))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL; FINITE_RESTRICT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "SMI" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
              TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "EV" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]));
      (MAP_EVERY X_GEN_TAC [`g0:K`; `f:K->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `g0:K`;
    `group_carrier(G:K group)`; `\g:K. (act:K->B->B) g (f (group_inv G g))`]
   GROUP_MODULE_ACT_GROUP_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `IMAGE (\g:K. group_mul G g0 g) (group_carrier G) =
                group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:K` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      DISCH_TAC THEN EXISTS_TAC `group_mul G (group_inv G g0) (y:K)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
                  [GSYM th]) THEN
  W(fun (_,gl) ->
      MP_TAC(PART_MATCH (lhand o rand) GROUP_SUM_IMAGE (lhand gl))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; group_coinduced_action; RESTRICTION; GROUP_INV; GROUP_MUL] THEN
  SUBGOAL_THEN `group_mul G (group_inv G (group_mul G g0 g)) g0 =
                group_inv G (g:K)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
              TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "EV" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]))];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION
           (ASSUME `group_module r G
                      (group_coinduced (G:K group) {group_id G}
                         (M:B group#(A->B->B)) (\g:K x:B. x))
                           (group_coinduced_action G)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 (LABEL_TAC "ICL") (K ALL_TAC))) THEN
  SUBGOAL_THEN
    `module_homomorphism r
       (group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
          (\g:K x:B. x),M)
                  (\f:K->B. group_sum (FST M) (group_carrier G)
                              (\g. (act:K->B->B) g (f (group_inv G g))))`
  (LABEL_TAC "EMH") THENL
   [USE_THEN "EH" (fun th -> SMT_TAC[th; group_module_homomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN
    `group_submodule r G (group_coinduced (G:K group) {group_id G}
     (M:B group#(A->B->B)) (\g:K x:B. x)) (group_coinduced_action G)
     (group_kernel (FST(group_coinduced (G:K group) {group_id G}
     (M:B group#(A->B->B)) (\g:K x:B. x)),FST M) (\f:K->B. group_sum (FST M)
     (group_carrier G) (\g. (act:K->B->B) g (f (group_inv G g)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL_GEN];
      MAP_EVERY X_GEN_TAC [`g:K`; `f:K->B`] THEN
                           REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
                           ASM_SMT_TAC[group_module_homomorphism]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "EH" ACCEPT_TAC;
    MATCH_MP_TAC (PURE_REWRITE_RULE[module_on; group_div] GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[group_module_homomorphism] THEN
     (MP_TAC(ISPECL
      [`r:A ring`;
       `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
          (\g:K x:B. x)`;
       `group_kernel
          (FST(group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
                 (\g:K x:B. x)),FST M)
          (\f:K->B. group_sum (FST M) (group_carrier G)
                      (\g. (act:K->B->B) g (f (group_inv G g))))`]
                    (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
      SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE]);
    (REWRITE_TAC[short_exact_module_sequence; module_exactness; MODULE_EPIMORPHISM;
       (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)`;
    `group_kernel
       (FST(group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
              (\g:K x:B. x)),FST M)
       (\f:K->B. group_sum (FST M) (group_carrier G)
                   (\g. (act:K->B->B) g (f (group_inv G g))))`]
                (REWRITE_RULE[module_on] MODULE_MONOMORPHISM_INCLUSION)) THEN
  SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN DISCH_THEN(K ALL_TAC) THEN
  USE_THEN "EMH" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[group_image; IMAGE_ID; CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_KERNEL;
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `RESTRICTION (group_carrier G)
                (\z:K. if z = group_id G then a else
                         group_id(FST(M:B group#(A->B->B))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; GROUP_ID]]) THEN
    (CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
    `group_sum (FST(M:B group#(A->B->B))) (group_carrier (G:K group))
                        (\g. if g = group_id G then (act:K->B->B) g a else
                               group_id(FST M))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM_EQ; RESTRICTION; GROUP_INV; GROUP_INV_EQ_ID];
    ASM_SIMP_TAC[GROUP_SUM_DELTA; GROUP_ID]])]);;

let GROUP_TATE_DIMENSION_SHIFT_DOWN = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k eps KM.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        eps = (\f:K->B. group_sum (FST M) (group_carrier G)
                                  (\g. act g (f (group_inv G g)))) /\
        KM = (subgroup_generated
                (FST(group_coinduced G {group_id G} M (\g:K x:B. x)))
                (group_kernel
                   (FST(group_coinduced G {group_id G} M (\g:K x:B. x)),FST M)
                   eps),
              SND(group_coinduced G {group_id G} M (\g:K x:B. x)))
        ==> module_isomorphism r
             (group_tate_cohomology (subgroup_generated G h) M act k,
              group_tate_cohomology (subgroup_generated G h) KM
                (group_coinduced_action G) (k + &1))
             (group_tate_connecting_map (subgroup_generated G h)
                (KM,group_coinduced G {group_id G} M (\g:K x:B. x))
                (group_coinduced_action G,group_coinduced_action G)
                ((\x. x),eps) k)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  ASM_SMT_TAC[group_module; GROUP_COINDUCED_TRIVIAL_SUBGROUP; GROUP_TATE_CONNECTING_MAP_ISOMORPHISM;
    GROUP_MODULE_SUBGROUP_GENERATED; GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET;
    GROUP_TATE_COHOMOLOGY_COINDUCED_RESTRICTED; GROUP_COINDUCED_AUGMENTATION]);;


(* ------------------------------------------------------------------------- *)
(* Corestriction after restriction is the index.                             *)
(* ------------------------------------------------------------------------- *)

(* The power of a class contains the power of a representative, and degree-0 *)
(* representatives are cocycles (GROUP_TATE_COHOMOLOGY_CLASS_POW). In degree *)
(* 0, cor o res is the norm of an invariant over the cosets, the [G:H]-th    *)
(* power (GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION_ZERO). The         *)
(* identity cor(res x) = x^[G:H] transports along G-module isomorphisms      *)
(* (GROUP_TATE_CORESTRICTION_RESTRICTION_TRANSPORT) and passes from degree k *)
(* to k+1 through the up shift and from k+1 to k through the down shift,     *)
(* since res and cor commute with the connecting maps                        *)
(* (GROUP_TATE_CORESTRICTION_RESTRICTION_UP, _DOWN). The shifted modules     *)
(* live in other types, so the induction runs at the type (num->K)->B with   *)
(* isomorphic copies (GROUP_MODULE_ISOMORPHIC_COPY_INVERSE,                  *)
(* SELECT_PREIMAGE_EQ), as Algebra's GROUP_SHAPIRO does, and                 *)
(* gives the identity in every degree                                        *)
(* (GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION).                        *)

let GROUP_TATE_COHOMOLOGY_CLASS_POW = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) k x c n.
        group_module r G M act /\ FINITE(group_carrier G) /\
        x IN group_carrier(FST(group_tate_cohomology G M act k)) /\ c IN x
        ==> group_pow (FST(group_cochains G M
                (if &0 <= k then num_of_int k else num_of_int(--k - &1)))) c
                  n IN
            group_pow (FST(group_tate_cohomology G M act k)) x n /\
            (k = &0 ==> c IN group_cocycles G M act 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TATE_NAMES_TAC "" [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
  TATE_FACT_TAC GROUP_TATE_DIFFERENTIAL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\j:int. group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= j then num_of_int j else num_of_int(--j - &1))`;
    `(D:K group->int->((num->K)->B)->(num->K)->B) G`; `k:int`]
   MODULE_COMPLEX_KERNEL_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_GROUP_COCHAINS; GROUP_MODULE_IMP_MODULE];
    BETA_TAC THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_cochains (G:K group) (M:B group#(A->B->B))
       (if &0 <= k then num_of_int k else num_of_int(--k - &1))`;
    `group_kernel (FST(group_cochains G (M:B group#(A->B->B)) (if &0 <= k then
     num_of_int k else num_of_int(--k - &1))), FST(group_cochains G M (if &0 <=
     k + &1 then num_of_int(k + &1) else num_of_int(--(k + &1) - &1))))
     ((D:K group->int->((num->K)->B)->(num->K)->B) G k)`;
    `group_image (FST(group_cochains G (M:B group#(A->B->B)) (if &0 <= k - &1
     then num_of_int(k - &1) else num_of_int(--(k - &1) - &1))),
     FST(group_cochains G M (if &0 <= k then num_of_int k else
     num_of_int(--k - &1)))) ((D:K group->int->((num->K)->B)->(num->K)->B) G
     (k - &1))`] SUBQUOTIENT_CLASS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_GROUP_COCHAINS; group_module];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "NS")
                 (CONJUNCTS_THEN2 (LABEL_TAC "CS")
      (CONJUNCTS_THEN2 (K ALL_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "cos") (K ALL_TAC)))))] THEN
  UNDISCH_TAC `x IN
               group_carrier(FST(group_tate_cohomology (G:K group)
                                   (M:B group#(A->B->B)) (act:K->B->B) k))`
                                     THEN
  REWRITE_TAC[group_tate_cohomology; LET_DEF; LET_END_DEF] THEN
  TATE_FOLD_TAC THEN DISCH_TAC THEN
  USE_THEN "cos" (MP_TAC o SPECL [`x:((num->K)->B)->bool`;
                                  `c:(num->K)->B`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ck") SUBST1_TAC) THEN CONJ_TAC THENL
   [REWRITE_TAC[quotient_module] THEN
    W(fun (_,gl) ->
        MP_TAC(PART_MATCH (lhand o rand) QUOTIENT_GROUP_POW (rand gl))) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[GROUP_POW_SUBGROUP_GENERATED; IN_RIGHT_COSET_SELF; NORMAL_SUBGROUP_IMP_SUBGROUP;
      GROUP_POW];
    DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "ck" MP_TAC THEN
    TATE_UNFOLD_TAC THEN REWRITE_TAC[group_cocycles; INT_ARITH `&0:int <= &0`;
                INT_ARITH `&0 + &1:int = &1`; INT_ARITH `&0:int <= &1`;
                NUM_OF_INT_OF_NUM; ETA_AX] THEN REWRITE_TAC[ONE]]);;

let GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h x.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        x IN group_carrier(FST(group_tate_cohomology G M act (&0)))
        ==> group_tate_cohomology_corestriction G h M act (&0)
              (group_tate_cohomology_restriction G h M act (&0) x) =
            group_pow (FST(group_tate_cohomology G M act (&0))) x
              (CARD {left_coset G g h |g| g IN group_carrier G})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {left_coset G g h |g| g IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `n =
              CARD {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `&0:int`]
   GROUP_TATE_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sel") (LABEL_TAC "eq")) THEN
  SUBGOAL_THEN `(@c:(num->K)->B. c IN x) IN x` ASSUME_TAC THENL
   [USE_THEN "sel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = @c:(num->K)->B. c IN x` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `&0:int`;
    `x:((num->K)->B)->bool`; `c:(num->K)->B`; `n:num`]
   GROUP_TATE_COHOMOLOGY_CLASS_POW) THEN
  ASM_REWRITE_TAC[INT_ARITH `&0:int <= &0`; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "cyc")) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_RESTRICTION_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin") (LABEL_TAC "rrep")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`;
    `group_tate_cohomology_restriction G h (M:B group#(A->B->B))
       (act:K->B->B) (&0) x`;
    `RESTRICTION (group_tuples (subgroup_generated (G:K group) h) 0)
       (c:(num->K)->B)`] GROUP_TATE_COHOMOLOGY_CORESTRICTION_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "crep")) THEN
  USE_THEN "eq" MATCH_MP_TAC THEN
  EXISTS_TAC `group_pow (FST(group_cochains G (M:B group#(A->B->B)) 0))
                (c:(num->K)->B) n` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cin" ACCEPT_TAC;
    MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    USE_THEN "pw" ACCEPT_TAC] THEN
  SUBGOAL_THEN
    `group_pow (FST(group_cochains G (M:B group#(A->B->B)) 0))
       (c:(num->K)->B) n =
                RESTRICTION (group_tuples (G:K group) 0)
                 (\t. group_module_relative_norm G h M (act:K->B->B)
                       (RESTRICTION
                          (group_tuples (subgroup_generated G h) 0) c t))`
  (fun th -> REWRITE_TAC[th] THEN USE_THEN "crep" ACCEPT_TAC) THEN
  ASM_SMT_TAC[GROUP_COCHAINS_POW; GROUP_COCYCLES_0; RESTRICTION_EXTENSION; IN_GROUP_TUPLES;
    RESTRICTION; GROUP_MODULE_RELATIVE_NORM_RESTRICTION; FINITE_LEFT_COSETS_GROUP_COSETS;
    CARD_LEFT_COSETS_GROUP_COSETS]);;

let GROUP_TATE_CORESTRICTION_RESTRICTION_TRANSPORT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) (act':K->C->C)
     u v h k n.
        group_module r G M act /\ group_module r G N act' /\
        FINITE(group_carrier G) /\ h subgroup_of G /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        group_module_homomorphism r G (N,M) (act',act) v /\
        (!x. x IN group_carrier(FST M) ==> v(u x) = x) /\
        (!y. y IN group_carrier(FST N) ==> u(v y) = y) /\
        (!y. y IN group_carrier(FST(group_tate_cohomology G N act' k))
             ==> group_tate_cohomology_corestriction G h N act' k
                   (group_tate_cohomology_restriction G h N act' k y) =
                 group_pow (FST(group_tate_cohomology G N act' k)) y n)
        ==> !x. x IN group_carrier(FST(group_tate_cohomology G M act k))
                ==> group_tate_cohomology_corestriction G h M act k
                      (group_tate_cohomology_restriction G h M act k x) =
                    group_pow (FST(group_tate_cohomology G M act k)) x n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:((num->K)->B)->bool` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[]
     (CONJ (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)
           (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th)))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (ASSUME_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inj")))) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
             CONJUNCT1) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_CORESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
             CONJUNCT1) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_TATE_COHOMOLOGY_CORESTRICTION_MAP;
    GSYM GROUP_TATE_COHOMOLOGY_RESTRICTION_MAP] THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_MAP) THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; GROUP_HOMOMORPHISM_POW]);;

let GROUP_TATE_CORESTRICTION_RESTRICTION_UP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k n.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        (!y. y IN group_carrier(FST(group_tate_cohomology G
                    (group_dimension_shift G M act)
                      (group_dimension_shift_action G M act) k))
             ==> group_tate_cohomology_corestriction G h
                   (group_dimension_shift G M act)
                   (group_dimension_shift_action G M act) k
                   (group_tate_cohomology_restriction G h
                      (group_dimension_shift G M act)
                      (group_dimension_shift_action G M act) k y) =
                 group_pow (FST(group_tate_cohomology G
                                  (group_dimension_shift G M act)
                                  (group_dimension_shift_action G M act)
                                    k)) y n)
        ==> !x. x IN group_carrier(FST(group_tate_cohomology G M act (k + &1)))
                ==> group_tate_cohomology_corestriction G h M act (k + &1)
                      (group_tate_cohomology_restriction G h M act (k + &1) x) =
                    group_pow (FST(group_tate_cohomology G M act
                                     (k + &1))) x n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IH")))) THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)`;
    `group_coinduced_action (G:K group):K->(K->B)->K->B`;
    `group_dimension_shift (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_dimension_shift_action (G:K group) (M:B group#(A->B->B))
       (act:K->B->B)`;
    `group_coinduced_embedding (G:K group) (act:K->B->B)`;
    `group_dimension_shift_projection (G:K group) (M:B group#(A->B->B))
       (act:K->B->B)`;
    `k:int`] GROUP_TATE_CONNECTING_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_COINDUCED];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[]
     (CONJ (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)
           (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th)))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (ASSUME_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "onto") (K ALL_TAC)))) THEN
  USE_THEN "onto" (MP_TAC o SPEC `x:((num->K)->B)->bool` o
                   GEN_REWRITE_RULE I [EXTENSION] o SYM) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((num->K)->(K->B)->bool)->bool`
               (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_RESTRICTION_CONNECTING] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `group_dimension_shift (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_dimension_shift_action (G:K group) (M:B group#(A->B->B))
       (act:K->B->B)`;
    `h:K->bool`; `k:int`] GROUP_TATE_COHOMOLOGY_RESTRICTION) THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; GROUP_TATE_COHOMOLOGY_CORESTRICTION_CONNECTING;
    GROUP_HOMOMORPHISM_POW]);;

let GROUP_TATE_CORESTRICTION_RESTRICTION_DOWN = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k n eps KM.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        eps = (\f:K->B. group_sum (FST M) (group_carrier G)
                                  (\g. act g (f (group_inv G g)))) /\
        KM = (subgroup_generated
                (FST(group_coinduced G {group_id G} M (\g:K x:B. x)))
                (group_kernel
                   (FST(group_coinduced G {group_id G} M (\g:K x:B. x)),FST M)
                   eps),
              SND(group_coinduced G {group_id G} M (\g:K x:B. x))) /\
        (!y. y IN group_carrier(FST(group_tate_cohomology G KM
                                     (group_coinduced_action G) (k + &1)))
             ==> group_tate_cohomology_corestriction G h KM
                   (group_coinduced_action G) (k + &1)
                   (group_tate_cohomology_restriction G h KM
                      (group_coinduced_action G) (k + &1) y) =
                 group_pow (FST(group_tate_cohomology G KM
                                  (group_coinduced_action G) (k + &1))) y n)
        ==> !x. x IN group_carrier(FST(group_tate_cohomology G M act k))
                ==> group_tate_cohomology_corestriction G h M act k
                      (group_tate_cohomology_restriction G h M act k x) =
                    group_pow (FST(group_tate_cohomology G M act k)) x n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eps" o SYM)
         (CONJUNCTS_THEN2 (LABEL_TAC "KM" o SYM) (LABEL_TAC "IH")))))) THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_COINDUCED_AUGMENTATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `group_module r G
       (group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
          (\g:K x:B. x)) (group_coinduced_action G)` ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(TATE_COINDUCED_FACTS()));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `KM:(K->B) group#(A->(K->B)->K->B)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`;
    `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `\x:K->B. x`;
    `eps:(K->B)->B`;
    `k:int`] GROUP_TATE_CONNECTING_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[GROUP_TATE_COHOMOLOGY_COINDUCED];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[]
     (CONJ (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)
           (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th)))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
               (fun th -> ASSUME_TAC th THEN
                ASSUME_TAC(MATCH_MP
                             MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))
    (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inj")))) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
             CONJUNCT1) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_CORESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
             CONJUNCT1) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `h:K->bool`;
    `KM:(K->B) group#(A->(K->B)->K->B)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`;
    `group_coinduced (G:K group) {group_id G} (M:B group#(A->B->B))
       (\g:K x:B. x)`;
    `(group_coinduced_action (G:K group):K->(K->B)->K->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `\x:K->B. x`;
    `eps:(K->B)->B`;
    `k:int`;
    `group_tate_cohomology_restriction G h (M:B group#(A->B->B))
       (act:K->B->B) k x`] GROUP_TATE_COHOMOLOGY_CORESTRICTION_CONNECTING) THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["eps"; "KM"] THEN
  ASM_SMT_TAC[GROUP_TATE_COHOMOLOGY_RESTRICTION_CONNECTING; MODULE_HOMOMORPHISM_IN_CARRIER;
    GROUP_HOMOMORPHISM_POW]);;

let GROUP_MODULE_ISOMORPHIC_COPY_INVERSE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (f:B->C).
        group_module r G M act /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
               f x = f y ==> x = y)
        ==> ?(N:C group#(A->C->C)) act' g.
               group_module r G N act' /\
               group_module_homomorphism r G (M,N) (act,act') f /\
               group_module_homomorphism r G (N,M) (act',act) g /\
               (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
               (!y. y IN group_carrier(FST N) ==> f(g y) = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_ISOMORPHIC_COPY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:C group#(A->C->C)`
               (X_CHOOSE_THEN `act':K->C->C` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`N:C group#(A->C->C)`; `act':K->C->C`; `g:C->B`] THEN
  ASM_SMT_TAC[group_module_homomorphism; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
    MODULE_HOMOMORPHISM_IN_CARRIER; GROUP_MODULE_ACTION]);;

let SELECT_PREIMAGE_EQ = prove
 (`!(v:A->B) s t x y.
        IMAGE v s = t /\ x IN t /\ y IN t /\
        (@a. a IN s /\ v a = x) = (@a. a IN s /\ v a = y)
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(?a. a IN s /\ (v:A->B) a = x) /\ (?a. a IN s /\ v a = y)`
    MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SELECT_RULE)) THEN ASM_MESON_TAC[]);;

let GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k x.
        group_module r G M act /\ FINITE(group_carrier G) /\ h subgroup_of G /\
        x IN group_carrier(FST(group_tate_cohomology G M act k))
        ==> group_tate_cohomology_corestriction G h M act k
              (group_tate_cohomology_restriction G h M act k x) =
            group_pow (FST(group_tate_cohomology G M act k)) x
              (CARD {left_coset G g h |g| g IN group_carrier G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n =
              CARD {left_coset G g h |g| g IN group_carrier (G:K group)}` THEN
  SUBGOAL_THEN
    `!f g:K->(num->K)->B. (\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k)))
       f = (\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k))) g ==> f = g`
         (LABEL_TAC "IYI") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `t:num->K`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\k. if k = 0 then (a:K) else t(k - 1)`) THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!m. !(N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
       (act':K->((num->K)->B)->((num->K)->B)). group_module (r:A ring) G N act'
       ==> (!x. x IN
                group_carrier(FST(group_tate_cohomology (G:K group) N
                                    act' (&m)))
      ==> group_tate_cohomology_corestriction G (h:K->bool) N act' (&m)
            (group_tate_cohomology_restriction G h N act' (&m) x) =
          group_pow (FST(group_tate_cohomology G N act' (&m))) x (n:num))`
            (LABEL_TAC "QPOS") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [(REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
      MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_CORESTRICTION_RESTRICTION_ZERO THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[]);
      (X_GEN_TAC `m:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
       REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    MATCH_MP_TAC GROUP_TATE_CORESTRICTION_RESTRICTION_UP THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
      `act':K->((num->K)->B)->((num->K)->B)`]
     GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `group_dimension_shift (G:K group)
         (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
           (act':K->((num->K)->B)->((num->K)->B))`;
      `group_dimension_shift_action (G:K group)
         (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
           (act':K->((num->K)->B)->((num->K)->B))`;
      `(\X:(K->(num->K)->B)->bool.
          (\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k)))
            (@f. f IN group_carrier(FST(group_coinduced (G:K group) {group_id G}
                                          (N:((num->K)->B)
          group#(A->((num->K)->B)->((num->K)->B))) (\g:K x:(num->K)->B. x))) /\
          group_dimension_shift_projection (G:K group)
            (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
              (act':K->((num->K)->B)->((num->K)->B)) f = X))`]
     GROUP_MODULE_ISOMORPHIC_COPY_INVERSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`X:(K->(num->K)->B)->bool`;
                           `X':(K->(num->K)->B)->bool`] THEN
                           STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`group_dimension_shift_projection (G:K group)
           (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
             (act':K->((num->K)->B)->((num->K)->B))`;
        `group_carrier(FST(group_coinduced (G:K group) {group_id G}
                             (N:((num->K)->B)
                                group#(A->((num->K)->B)->((num->K)->B)))
                                  (\g:K x:(num->K)->B. x)))`;
        `group_carrier(FST(group_dimension_shift (G:K group)
                             (N:((num->K)->B)
                                group#(A->((num->K)->B)->((num->K)->B)))
                                  (act':K->((num->K)->B)->((num->K)->B))))`]
       SELECT_PREIMAGE_EQ) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o
                    check (fun th -> try
                             fst(dest_const(fst(strip_comb(concl th)))) =
                             "short_exact_module_sequence" with Failure _
                               -> false)) THEN
        SIMP_TAC[short_exact_module_sequence; MODULE_EPIMORPHISM;
                 group_image];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
                 `N':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`
      (X_CHOOSE_THEN `a'':K->((num->K)->B)->((num->K)->B)`
         (X_CHOOSE_THEN `w:((num->K)->B)->(K->(num->K)->B)->bool`
            STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `group_dimension_shift (G:K group)
         (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
           (act':K->((num->K)->B)->((num->K)->B))`;
      `group_dimension_shift_action (G:K group)
         (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
           (act':K->((num->K)->B)->((num->K)->B))`;
      `N':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
      `a'':K->((num->K)->B)->((num->K)->B)`;
      `(\X:(K->(num->K)->B)->bool.
          (\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k)))
            (@f. f IN group_carrier(FST(group_coinduced (G:K group) {group_id G}
                                          (N:((num->K)->B)
          group#(A->((num->K)->B)->((num->K)->B))) (\g:K x:(num->K)->B. x))) /\
          group_dimension_shift_projection (G:K group)
            (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
              (act':K->((num->K)->B)->((num->K)->B)) f = X))`;
      `w:((num->K)->B)->(K->(num->K)->B)->bool`; `h:K->bool`; `&m:int`;
      `n:num`] GROUP_TATE_CORESTRICTION_RESTRICTION_TRANSPORT) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "IH" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[])];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!m. !(N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
       (act':K->((num->K)->B)->((num->K)->B)). group_module (r:A ring) G N act'
       ==> (!x. x IN
                group_carrier(FST(group_tate_cohomology (G:K group) N act'
                                    (--(&m))))
      ==> group_tate_cohomology_corestriction G (h:K->bool) N act' (--(&m))
            (group_tate_cohomology_restriction G h N act' (--(&m)) x) =
          group_pow (FST(group_tate_cohomology G N act' (--(&m)))) x (n:num))`
            (LABEL_TAC "QNEG") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [(REWRITE_TAC[INT_NEG_0] THEN USE_THEN "QPOS" (MP_TAC o SPEC `0`) THEN
       REWRITE_TAC[]);
      (X_GEN_TAC `m:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
       REPEAT GEN_TAC THEN DISCH_TAC THEN
       ABBREV_TAC
        `eps = \f:K->(num->K)->B.
                 group_sum
                  (FST(N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))))
                  (group_carrier (G:K group))
                  (\g. (act':K->((num->K)->B)->((num->K)->B)) g
                        (f (group_inv G g)))` THEN
       ABBREV_TAC
        `KM = (subgroup_generated
                (FST(group_coinduced (G:K group) {group_id G}
                       (N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B)))
                       (\g:K x:(num->K)->B. x)))
                (group_kernel (FST(group_coinduced G {group_id G} N
                                     (\g:K x:(num->K)->B. x)),FST N)
                              (eps:(K->(num->K)->B)->(num->K)->B)),
               SND(group_coinduced G {group_id G} N
                     (\g:K x:(num->K)->B. x)))` THEN
    MATCH_MP_TAC GROUP_TATE_CORESTRICTION_RESTRICTION_DOWN THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `eps:(K->(num->K)->B)->(num->K)->B`;
      `KM:(K->(num->K)->B) group#(A->(K->(num->K)->B)->K->(num->K)->B)`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(TATE_INSTANCE []
     [`r:A ring`; `G:K group`;
      `N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
      `act':K->((num->K)->B)->((num->K)->B)`]
     GROUP_COINDUCED_AUGMENTATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `KM:(K->(num->K)->B) group#(A->(K->(num->K)->B)->K->(num->K)->B)`;
      `(group_coinduced_action
          (G:K group):K->(K->(num->K)->B)->K->(num->K)->B)`;
      `(\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k)))`]
     GROUP_MODULE_ISOMORPHIC_COPY_INVERSE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
                 `N':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`
      (X_CHOOSE_THEN `a'':K->((num->K)->B)->((num->K)->B)`
         (X_CHOOSE_THEN `w:((num->K)->B)->(K->(num->K)->B)`
            STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `KM:(K->(num->K)->B) group#(A->(K->(num->K)->B)->K->(num->K)->B)`;
      `(group_coinduced_action
          (G:K group):K->(K->(num->K)->B)->K->(num->K)->B)`;
      `N':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
      `a'':K->((num->K)->B)->((num->K)->B)`;
      `(\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k)))`;
      `w:((num->K)->B)->(K->(num->K)->B)`; `h:K->bool`;
      `--(&(SUC m)) + &1:int`; `n:num`]
     GROUP_TATE_CORESTRICTION_RESTRICTION_TRANSPORT) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `!x:int. --(x + &1) + &1 = --x`] THEN
    USE_THEN "IH" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\b:B. \s:num->K. b`] GROUP_MODULE_ISOMORPHIC_COPY_INVERSE) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
   ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
               `N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`
    (X_CHOOSE_THEN `a:K->((num->K)->B)->((num->K)->B)`
       (X_CHOOSE_THEN `w:((num->K)->B)->B` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `N:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `a:K->((num->K)->B)->((num->K)->B)`; `\b:B. \s:num->K. b`;
    `w:((num->K)->B)->B`; `h:K->bool`; `k:int`; `n:num`]
   GROUP_TATE_CORESTRICTION_RESTRICTION_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
      (SPEC `k:int` INT_IMAGE) THENL
     [USE_THEN "QPOS" (fun th -> MATCH_MP_TAC(SPEC `m:num` th)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "QNEG" (fun th -> MATCH_MP_TAC(SPEC `m:num` th)) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The augmentation kernel I_G (as KM): at every subgroup h, H^1(h, KM) has  *)
(* |h| elements and H^2(h, KM) is trivial.                                   *)
(* ------------------------------------------------------------------------- *)

(* The augmentation kernel I_G is taken as the kernel KM of the augmentation *)
(* of the module coinduced from the trivial subgroup to Z (the               *)
(* GROUP_COINDUCED_AUGMENTATION form). At every subgroup h, H^1(h, KM) has   *)
(* |h| elements and H^2(h, KM) is trivial                                    *)
(* (GROUP_COHOMOLOGY_AUGMENTATION_KERNEL). GROUP_TATE_DIMENSION_SHIFT_DOWN   *)
(* gives Hhat^k(h, Z) = Hhat^(k+1)(h, KM). Hhat^0(h, Z) has |h| elements     *)
(* (Algebra's GROUP_TATE_COHOMOLOGY_TRIVIAL_INTEGERS), and H^1(h, Z) =       *)
(* Hom(h, Z) is trivial for h finite.                                        *)

let GROUP_COHOMOLOGY_AUGMENTATION_KERNEL = prove
 (`!G eps KM h.
        FINITE(group_carrier (G:K group)) /\ h subgroup_of G /\
        eps = (\f:K->int. group_sum (FST(ring_module integer_ring))
                                    (group_carrier G)
                                      (\g. f (group_inv G g))) /\
        KM = (subgroup_generated
                (FST(group_coinduced G {group_id G} (ring_module integer_ring)
                                     (\g:K x:int. x)))
                (group_kernel
                   (FST(group_coinduced G {group_id G}
                        (ring_module integer_ring)
                                        (\g:K x:int. x)),
                    FST(ring_module integer_ring))
                   eps),
              SND(group_coinduced G {group_id G} (ring_module integer_ring)
                                 (\g:K x:int. x)))
        ==> group_carrier(FST(group_cohomology (subgroup_generated G h) KM
                               (group_coinduced_action G) 1))
              HAS_SIZE CARD h /\
            trivial_group(FST(group_cohomology (subgroup_generated G h) KM
                               (group_coinduced_action G) 2))`,
  let h1z = prove
   (`!H:K group.
        FINITE(group_carrier H)
        ==> trivial_group(FST(group_cohomology H (ring_module integer_ring)
                                (\g:K x:int. x) 1))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `H:K group` GROUP_TATE_COHOMOLOGY_TRIVIAL_INTEGERS) THEN
    ASM_REWRITE_TAC[GSYM RING_MODULE_INTEGER_RING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th ->
               REWRITE_TAC[MATCH_MP TRIVIAL_GROUP_COHOMOLOGY_1 th]) THEN
    REWRITE_TAC[crossed_homomorphisms; principal_crossed_homomorphisms; group_div;
      RING_MODULE_INTEGER_RING; zmodule; INTEGER_GROUP; IN_UNIV; INT_ADD_RINV; EXTENSION;
      IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `f:K->int` THEN EQ_TAC THENL
     [STRIP_TAC;
      ASM_SMT_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; GROUP_MUL]] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier H:K->bool` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    SUBGOAL_THEN `!m. (f:K->int)(group_pow H (x:K) m) = &m * f x` MP_TAC THENL
     [INDUCT_TAC THEN
      ASM_SMT_TAC[group_pow; GROUP_POW; GROUP_MUL_LID];
      ASM_SMT_TAC[GROUP_POW_ELEMENT_ORDER; group_pow; INT_ENTIRE;
        FINITE_GROUP_ELEMENT_ORDER_NONZERO]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(h:K->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring (G:K group) (ring_module integer_ring)
      (\g:K x:int. x) /\
    group_module integer_ring (subgroup_generated G (h:K->bool))
      (ring_module integer_ring) (\g:K x:int. x) /\
    group_carrier(FST(group_tate_cohomology_0 (subgroup_generated G h)
                       (ring_module integer_ring) (\g:K x:int. x)))
    HAS_SIZE CARD h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_TATE_COHOMOLOGY_TRIVIAL_INTEGERS; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
     RING_MODULE_INTEGER_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `ring_module integer_ring`;
                   `(\g:K x:int. x)`; `h:K->bool`; `&0:int`;
                   `eps:(K->int)->int`;
                   `KM:(K->int)group#(int->(K->int)->(K->int))`]
      GROUP_TATE_DIMENSION_SHIFT_DOWN) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INT_ADD_LID] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP) THEN
    SIMP_TAC[GROUP_TATE_COHOMOLOGY_POSITIVE; ARITH_RULE `~(1 = 0)`] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th)]) THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated G (h:K->bool)`;
                   `ring_module integer_ring`; `(\g:K x:int. x)`]
      GROUP_TATE_COHOMOLOGY_ZERO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    DISCH_THEN(CHOOSE_THEN
     (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP)) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`integer_ring`; `G:K group`; `ring_module integer_ring`;
                   `(\g:K x:int. x)`; `h:K->bool`; `&1:int`;
                   `eps:(K->int)->int`;
                   `KM:(K->int)group#(int->(K->int)->(K->int))`]
      GROUP_TATE_DIMENSION_SHIFT_DOWN) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[INT_ARITH `&1 + &1:int = &2`; GROUP_TATE_COHOMOLOGY_POSITIVE;
      ARITH_RULE `~(1 = 0) /\ ~(2 = 0)`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY) THEN
    MATCH_MP_TAC h1z THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;
