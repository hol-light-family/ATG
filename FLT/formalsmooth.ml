(* ========================================================================= *)
(* Formally smooth ring maps. With P = r[X_x : x IN s] (poly_ring r          *)
(* (ring_carrier s)) and J the kernel of X_x |-> x, formally_smooth_algebra  *)
(* (r,s) h says that P/J^2 -> s has an r-algebra section, so no test ring is *)
(* quantified over. FORMALLY_SMOOTH_ALGEBRA_LIFT_EPIMORPHISM gives the       *)
(* lifting property along square-zero extensions of every type, and          *)
(* FORMALLY_SMOOTH_ALGEBRA_EQ_SECTIONS characterizes formal smoothness by    *)
(* sections of the square-zero extensions of s of the type of P/J^2.         *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 46 theorems of this file are kept.   *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;

(* ------------------------------------------------------------------------- *)
(* The constant. With P = r[X_x : x IN s] and J = ker(P -> s), formally      *)
(* smooth: P/J^2 -> s has an r-algebra section.                              *)
(* ------------------------------------------------------------------------- *)

let formally_smooth_algebra = new_definition
 `formally_smooth_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism (r,s) h /\
        ?sec:B->(((B->num)->A)->bool).
          algebra_homomorphism
           (r,s,quotient_ring (poly_ring r (ring_carrier s))
                  (ideal_pow (poly_ring r (ring_carrier s))
                    (ring_kernel (poly_ring r (ring_carrier s),s)
                       (poly_extend (r,s) h (\y. y))) 2))
           (h,ring_coset (poly_ring r (ring_carrier s))
                (ideal_pow (poly_ring r (ring_carrier s))
                  (ring_kernel (poly_ring r (ring_carrier s),s)
                     (poly_extend (r,s) h (\y. y))) 2) o poly_const r)
           sec /\
          !x. x IN ring_carrier s
              ==> ?q. q IN ring_carrier (poly_ring r (ring_carrier s)) /\
                      poly_extend (r,s) h (\y. y) q = x /\
                      sec x =
                      ring_coset (poly_ring r (ring_carrier s))
                       (ideal_pow (poly_ring r (ring_carrier s))
                         (ring_kernel (poly_ring r (ring_carrier s),s)
                            (poly_extend (r,s) h (\y. y))) 2)
                       q`;;

(* ------------------------------------------------------------------------- *)
(* Lifting along square-zero extensions of any type, and the sections of the *)
(* square-zero extensions of s that characterize formal smoothness.          *)
(* ------------------------------------------------------------------------- *)

let FORMALLY_SMOOTH_ALGEBRA_LIFT_EPIMORPHISM = prove
 (`!(r:A ring) (s:B ring) h (b:C ring) (c:D ring) p gb u.
        formally_smooth_algebra (r,s) h /\
        ring_homomorphism (r,b) gb /\ ring_epimorphism (b,c) p /\
        (!x y. x IN ring_kernel (b,c) p /\ y IN ring_kernel (b,c) p
               ==> ring_mul b x y = ring_0 b) /\
        ring_homomorphism (s,c) u /\
        (!a. a IN ring_carrier r ==> p (gb a) = u (h a))
        ==> ?v. ring_homomorphism (s,b) v /\
                (!a. a IN ring_carrier r ==> v (h a) = gb a) /\
                (!x. x IN ring_carrier s ==> p (v x) = u x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formally_smooth_algebra; algebra_homomorphism;
              ring_epimorphism] THEN
  ABBREV_TAC `P = poly_ring r (ring_carrier(s:B ring)):((B->num)->A) ring` THEN
  ABBREV_TAC `ev = poly_extend (r,s) (h:A->B) (\y:B. y)` THEN
  ABBREV_TAC
   `J2 = ideal_pow P (ring_kernel (P,s:B ring) (ev:((B->num)->A)->B)) 2` THEN
  ABBREV_TAC `kp = ring_kernel (b:C ring,c:D ring) (p:C->D)` THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `sec:B->(((B->num)->A)->bool)` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_ideal b (kp:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  (* representatives in b of the values of u *)
  SUBGOAL_THEN
   `?rep. !x:B. x IN ring_carrier s
                ==> (rep:B->C) x IN ring_carrier b /\
                    (p:C->D) (rep x) = (u:B->D) x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; IN_IMAGE];
    ALL_TAC] THEN
  (* lft : P -> b lifting u o ev *)
  ABBREV_TAC `lft = poly_extend (r,b) (gb:A->C) (rep:B->C)` THEN
  SUBGOAL_THEN `ring_homomorphism (P,b) (lft:((B->num)->A)->C)` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (P,s) (ev:((B->num)->A)->B)` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `\y:B. y`]
    POLY_EXTEND_CONST) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `\y:B. y`]
    POLY_EXTEND_VAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:C ring`; `gb:A->C`; `rep:B->C`]
    POLY_EXTEND_CONST) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:C ring`; `gb:A->C`; `rep:B->C`]
    POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier P
        ==> (p:C->D) ((lft:((B->num)->A)->C) q) =
            (u:B->D) ((ev:((B->num)->A)->B) q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(B->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `b:C ring`; `c:D ring`; `gb:A->C`; `ring_carrier(s:B ring)`;
      `rep:B->C`; `p:C->D`; `q:(B->num)->A`]
     POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `c:D ring`; `h:A->B`; `ring_carrier(s:B ring)`;
      `\y:B. y`; `u:B->D`; `q:(B->num)->A`]
     POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
    EXISTS_TAC `ring_carrier(s:B ring)` THEN ASM_SIMP_TAC[o_THM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  (* lft maps the kernel into kp and kills J^2 *)
  SUBGOAL_THEN
   `IMAGE (lft:((B->num)->A)->C)
          (ring_kernel (P,s:B ring) (ev:((B->num)->A)->B)) SUBSET kp`
  ASSUME_TAC THENL
   [EXPAND_TAC "kp" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `J2 SUBSET ring_kernel (P,b) (lft:((B->num)->A)->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J2" THEN
    MP_TAC(ISPECL [`P:((B->num)->A) ring`; `b:C ring`;
                   `lft:((B->num)->A)->C`;
                   `ring_kernel (P,s:B ring) (ev:((B->num)->A)->B)`;
                   `kp:C->bool`; `2`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ideal_pow b kp 2 SUBSET {ring_0 (b:C ring)}` MP_TAC THENL
     [REWRITE_TAC[num_CONV `2`; IDEAL_POW_SUC] THEN
      ASM_SIMP_TAC[IDEAL_POW_1] THEN
      REWRITE_TAC[ideal_prod] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      REWRITE_TAC[RING_IDEAL_0; ring_setmul; SUBSET; FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[IN_SING];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM; IN_SING] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  (* the factorization psi : P/J^2 -> b, and v = psi o sec *)
  MP_TAC(ISPECL [`P:((B->num)->A) ring`; `b:C ring`;
                 `J2:((B->num)->A)->bool`; `lft:((B->num)->A)->C`]
    QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_POW];
    DISCH_THEN(X_CHOOSE_THEN `psi:(((B->num)->A)->bool)->C`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `(psi:(((B->num)->A)->bool)->C) o (sec:B->(((B->num)->A)->bool))` THEN
  ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_COMPOSE; POLY_CONST]);;

let FORMALLY_SMOOTH_ALGEBRA_EQ_SECTIONS = prove
 (`!(r:A ring) (s:B ring) h.
        formally_smooth_algebra (r,s) h <=>
        ring_homomorphism (r,s) h /\
        !(b:(((B->num)->A)->bool) ring) p gb.
          ring_epimorphism (b,s) p /\
          (!x y. x IN ring_kernel (b,s) p /\ y IN ring_kernel (b,s) p
                 ==> ring_mul b x y = ring_0 b) /\
          ring_homomorphism (r,b) gb /\
          (!a. a IN ring_carrier r ==> p (gb a) = h a)
          ==> ?v. ring_homomorphism (s,b) v /\
                  (!a. a IN ring_carrier r ==> v (h a) = gb a) /\
                  (!x. x IN ring_carrier s ==> p (v x) = x)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `formally_smooth_algebra (r:A ring,s:B ring) h` THEN
      SIMP_TAC[formally_smooth_algebra];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `b:(((B->num)->A)->bool) ring`; `s:B ring`;
                   `p:(((B->num)->A)->bool)->B`;
                   `gb:A->(((B->num)->A)->bool)`; `\x:B. x`]
      FORMALLY_SMOOTH_ALGEBRA_LIFT_EPIMORPHISM) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  REWRITE_TAC[formally_smooth_algebra; algebra_homomorphism; o_THM] THEN
  ABBREV_TAC `P = poly_ring r (ring_carrier(s:B ring)):((B->num)->A) ring` THEN
  ABBREV_TAC `ev = poly_extend (r,s) (h:A->B) (\y:B. y)` THEN
  ABBREV_TAC `J = ring_kernel (P,s:B ring) (ev:((B->num)->A)->B)` THEN
  ABBREV_TAC `J2 = ideal_pow P (J:((B->num)->A)->bool) 2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism (P,s) (ev:((B->num)->A)->B)` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `\y:B. y`]
    POLY_EXTEND_CONST) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `\y:B. y`]
    POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> poly_const r a IN ring_carrier (P:((B->num)->A) ring)) /\
    (!y:B. y IN ring_carrier s
           ==> poly_var (r:A ring) y IN ring_carrier P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[POLY_CONST; POLY_VAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal P (J:((B->num)->A)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal P (J2:((B->num)->A)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J2" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier P /\ (ev:((B->num)->A)->B) q = ring_0 s
        ==> q IN J`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN SIMP_TAC[ring_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(J2:((B->num)->A)->bool) SUBSET J` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_SUC_SUBSET; IDEAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q1 q2. q1 IN J /\ q2 IN J
            ==> ring_mul P q1 q2 IN (J2:((B->num)->A)->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_SUC; IDEAL_POW_1; RING_MUL_IN_IDEAL_PROD;
     RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  (* the projection pq : P/J^2 -> s *)
  MP_TAC(ISPECL [`P:((B->num)->A) ring`; `s:B ring`;
                 `J2:((B->num)->A)->bool`; `ev:((B->num)->A)->B`]
    QUOTIENT_RING_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pq:(((B->num)->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism (P,quotient_ring P J2)
                      (ring_coset P (J2:((B->num)->A)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (quotient_ring P (J2:((B->num)->A)->bool))
        ==> ?q. q IN ring_carrier P /\ z = ring_coset P J2 q`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the square-zero extension P/J^2 -> s has a section *)
  FIRST_X_ASSUM(MP_TAC o ISPECL
   [`quotient_ring P (J2:((B->num)->A)->bool)`;
    `pq:(((B->num)->A)->bool)->B`;
    `ring_coset P (J2:((B->num)->A)->bool) o poly_const (r:A ring)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[ring_epimorphism] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        EXISTS_TAC
         `ring_coset P (J2:((B->num)->A)->bool)
                     (poly_var (r:A ring) (y:B))` THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `P:((B->num)->A) ring` THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[ring_kernel; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      ASM_SMT_TAC[QUOTIENT_RING_MUL;
        QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_MUL];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `P:((B->num)->A) ring` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->(((B->num)->A)->bool)` MP_TAC) THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `v:B->(((B->num)->A)->bool)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?q. q IN ring_carrier P /\
        (v:B->(((B->num)->A)->bool)) x = ring_coset P J2 q`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `q:(B->num)->A` THEN ASM_SMT_TAC[]);;
