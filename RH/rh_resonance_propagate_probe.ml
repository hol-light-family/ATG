(* ========================================================================= *)
(* Propagation of probe depth. The propagation induction of                  *)
(* RH/rh_resonance_propagate_engine.ml with the target depth given by the    *)
(* convex potential (infimal convolution: Jensen at a retained packet, a     *)
(* Lipschitz estimate at an application of the controller) gives the seed    *)
(* depth at all main nodes; for the scrambled input the power rule at the    *)
(* prime-power exponent k (Frobenius in Z/q) gives the base estimate.        *)
(*                                                                           *)
(*   RH_RESONANCE_PROBE_PROPAGATION   the base estimate and the seed depth   *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_propagate_probe_spec.ml: the theorem is   *)
(* the conjunction of the base estimate and the seed depth at all main nodes *)
(* (no constant names it), for every type A of the depth algebras; its       *)
(* binder aty:A->bool only carries that type. The two conjuncts are          *)
(* RH_RESONANCE_PROBE_BASE and RH_RESONANCE_PROBE_SEED; the propagator of    *)
(* the induction is the lemma RH_RESONANCE_PROBE_PROBING, and                *)
(* RH_RESONANCE_PROBE_SEED_BASE_EQ writes the depth target on the input      *)
(* (rh_resonance_params_seed_base q p) as the potential of degree 1 on the   *)
(* band of the input.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "RH/rh_resonance_propagate_probe_spec.ml";;
needs "RH/rh_resonance_geometry_support.ml";;
needs "RH/rh_resonance_propagate_potential.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Apply an implication whose first hypothesis is one of the assumptions.    *)

let RH_RESONANCE_PROBE_ASM_TAC th =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th));;

let RH_RESONANCE_PROBE_RESTRICT_IN = prove
 (`!q (Es:E->bool) (x:E->int).
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q))
        ==> RESTRICTION Es x IN ring_carrier (rh_probes_signal_ring q Es)`,
  ASM_SMT_TAC[rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION]);;

let RH_RESONANCE_PROBE_RESTRICT_ZERO = prove
 (`!q (Es:E->bool).
        RESTRICTION Es (\e. ring_0 (integer_mod_ring q)) =
        ring_0 (rh_probes_signal_ring q Es)`,
  REWRITE_TAC[rh_probes_signal_ring; PRODUCT_RING]);;

let RH_RESONANCE_PROBE_RESTRICT_SUB = prove
 (`!q (Es:E->bool) (x:E->int) y.
        RESTRICTION Es (\e. ring_sub (integer_mod_ring q) (x e) (y e)) =
        ring_sub (rh_probes_signal_ring q Es) (RESTRICTION Es x)
                 (RESTRICTION Es y)`,
  ASM_SIMP_TAC[ring_sub; rh_probes_signal_ring; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_PROBE_RESTRICT_MUL = prove
 (`!q (Es:E->bool) (x:E->int) y.
        RESTRICTION Es (\e. ring_mul (integer_mod_ring q) (x e) (y e)) =
        ring_mul (rh_probes_signal_ring q Es) (RESTRICTION Es x)
                 (RESTRICTION Es y)`,
  ASM_SIMP_TAC[rh_probes_signal_ring; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_PROBE_RESTRICT_SUM = prove
 (`!q (Es:E->bool) (t:I->bool) (x:I->E->int).
        FINITE t /\
        (!l e. l IN t /\ e IN Es ==> x l e IN ring_carrier (integer_mod_ring q))
        ==> RESTRICTION Es (\e. ring_sum (integer_mod_ring q) t (\l. x l e)) =
            ring_sum (rh_probes_signal_ring q Es) t
              (\l. RESTRICTION Es (x l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_signal_ring] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_probes_signal_ring; RH_RESONANCE_PROBE_RESTRICT_IN];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_PROBE_RESTRICT_POW = prove
 (`!q (Es:E->bool) (x:E->int) N.
        RESTRICTION Es (\e. ring_pow (integer_mod_ring q) (x e) N) =
        ring_pow (rh_probes_signal_ring q Es) (RESTRICTION Es x) N`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow] THENL
   [REWRITE_TAC[rh_probes_signal_ring; PRODUCT_RING];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[rh_probes_signal_ring; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]]);;

let RH_RESONANCE_PROBE_FERMAT = prove
 (`!q x a.
        prime q /\ x IN ring_carrier (integer_mod_ring q)
        ==> ring_pow (integer_mod_ring q) x (q EXP a) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`a:num`,`a:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[EXP; RING_POW_POW;
    FINITE_INTEGRAL_DOMAIN_POW_CARD; INTEGRAL_DOMAIN_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
    CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

let RH_RESONANCE_PROBE_IOTA_IN = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int).
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q))
        ==> iota (RESTRICTION Es x) IN ring_carrier r`,
  ASM_SIMP_TAC[rh_probes_depth; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    RH_RESONANCE_PROBE_RESTRICT_IN]);;

let RH_RESONANCE_PROBE_HOM = prove
 (`!q (Es:E->bool) (r:A ring) iota has.
        rh_probes_depth q Es r iota has
        ==> ring_homomorphism (rh_probes_signal_ring q Es,r) iota`,
  SIMP_TAC[rh_probes_depth]);;

let RH_RESONANCE_PROBE_ZERO = prove
 (`!q (Es:E->bool) (r:A ring) iota has f.
        rh_probes_depth q Es r iota has
        ==> has (iota (RESTRICTION Es (\e. ring_0 (integer_mod_ring q)))) f`,
  ASM_SMT_TAC[RH_RESONANCE_PROBE_RESTRICT_ZERO; RING_HOMOMORPHISM_0; rh_probes_depth]);;

let RH_RESONANCE_PROBE_SUB = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) y f.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q) /\
                         y e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f /\ has (iota (RESTRICTION Es y)) f
        ==> has (iota (RESTRICTION Es
                   (\e. ring_sub (integer_mod_ring q) (x e) (y e)))) f`,
  ASM_SMT_TAC[RH_RESONANCE_PROBE_RESTRICT_SUB; RING_HOMOMORPHISM_SUB; RH_RESONANCE_PROBE_HOM;
    RH_RESONANCE_PROBE_RESTRICT_IN; RH_PROBES_DEPTH_HAS_SUB_SAME; RH_RESONANCE_PROBE_IOTA_IN]);;

let RH_RESONANCE_PROBE_MUL = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) y f g h.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q) /\
                         y e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f /\ has (iota (RESTRICTION Es y)) g /\
        (!U V. h (U + V) <= f U + g V)
        ==> has (iota (RESTRICTION Es
                   (\e. ring_mul (integer_mod_ring q) (x e) (y e)))) h`,
  ASM_SMT_TAC[RH_RESONANCE_PROBE_RESTRICT_MUL; RING_HOMOMORPHISM_MUL; RH_RESONANCE_PROBE_HOM;
    RH_RESONANCE_PROBE_RESTRICT_IN; RH_PROBES_DEPTH_HAS_MUL; RH_RESONANCE_PROBE_IOTA_IN]);;

let RH_RESONANCE_PROBE_MONO = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) f g.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f /\ (!P. g P <= f P)
        ==> has (iota (RESTRICTION Es x)) g`,
  ASM_SMT_TAC[RH_PROBES_DEPTH_HAS_MONO; RH_RESONANCE_PROBE_IOTA_IN]);;

let RH_RESONANCE_PROBE_NONNEG = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) f.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f
        ==> has (iota (RESTRICTION Es x)) (\P. max (f P) (&0))`,
  ASM_SMT_TAC[RH_PROBES_DEPTH_HAS_NONNEG; RH_RESONANCE_PROBE_IOTA_IN]);;

let RH_RESONANCE_PROBE_SUP = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) f g.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f /\ has (iota (RESTRICTION Es x)) g
        ==> has (iota (RESTRICTION Es x)) (\P. max (f P) (g P))`,
  ASM_SMT_TAC[RH_PROBES_DEPTH_HAS_SUP; RH_RESONANCE_PROBE_IOTA_IN]);;

let RH_RESONANCE_PROBE_MONO0 = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) f g.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f /\ (!P. g P <= max (f P) (&0))
        ==> has (iota (RESTRICTION Es x)) g`,
  ASM_SMT_TAC[RH_RESONANCE_PROBE_MONO; RH_RESONANCE_PROBE_NONNEG]);;

let RH_RESONANCE_PROBE_MONO2 = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int) f1 f2 g.
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q)) /\
        has (iota (RESTRICTION Es x)) f1 /\ has (iota (RESTRICTION Es x)) f2 /\
        (!P. g P <= max (f1 P) (f2 P))
        ==> has (iota (RESTRICTION Es x)) g`,
  ASM_SMT_TAC[RH_RESONANCE_PROBE_MONO; RH_RESONANCE_PROBE_SUP]);;

let RH_RESONANCE_PROBE_SUPPORTS = prove
 (`!q (V:(real^2)view) (iota:(idx->int)->A) has K (x:idx->int).
        rh_probes_depth_supports q iota has V /\ rh_cell K /\
        (!e. e IN rh_view_carrier V
             ==> x e IN ring_carrier (integer_mod_ring q)) /\
        rh_view_holds_on (rh_view_center V) K x
        ==> has (iota (RESTRICTION (rh_view_carrier V) x))
                (rh_pl_fun (rh_cell_support K))`,
  ASM_SMT_TAC[rh_probes_depth_supports; RH_RESONANCE_PROBE_RESTRICT_IN; RH_VIEW_HOLDS_ON_CONGR;
    RH_VIEW_REL_CENTER; RESTRICTION]);;

let RH_RESONANCE_PROBE_SUM = prove
 (`!q (Es:E->bool) (r:A ring) iota has (t:I->bool) (x:I->E->int) f.
        rh_probes_depth q Es r iota has /\ FINITE t /\
        (!l. l IN t
             ==> (!e. e IN Es ==> x l e IN ring_carrier (integer_mod_ring q)) /\
                 has (iota (RESTRICTION Es (x l))) f)
        ==> has (iota (RESTRICTION Es
                   (\e. ring_sum (integer_mod_ring q) t (\l. x l e)))) f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROBE_RESTRICT_SUM] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`\l. RESTRICTION (Es:E->bool) ((x:I->E->int) l)`;
                               `t:I->bool`] o
    MATCH_MP RING_HOMOMORPHISM_SUM o MATCH_MP RH_RESONANCE_PROBE_HOM) THEN
  ASM_SMT_TAC[RH_RESONANCE_PROBE_RESTRICT_IN; RH_PROBES_DEPTH_SUM; o_THM;
    RH_RESONANCE_PROBE_IOTA_IN]);;

let RH_RESONANCE_PROBE_PROBING = prove
 (`!q (p:num#real) (V:(real^2)view) (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V
        ==> rh_resonance_propagate_propagator p
              (rh_resonance_propagate_depth_window q p) V
              (integer_mod_ring q)
              (\i x U. has (iota (RESTRICTION (rh_view_carrier V) x))
                           (\P. if P IN U
                                then rh_resonance_propagate_potential q p i P
                                else &0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_propagate_propagator] THEN
  REPEAT CONJ_TAC THENL
   [(* congr *)
    ASM_SMT_TAC[RESTRICTION_EXTENSION];
    (* subset *)
    ASM_SMT_TAC[RH_RESONANCE_PROBE_MONO0];
    (* union *)
    ASM_SMT_TAC[RH_RESONANCE_PROBE_MONO2];
    (* zero *)
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_PROBE_ZERO];
    (* sub *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_PROBE_SUB];
    (* wall *)
    REPEAT STRIP_TAC THEN RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MONO THEN
                          EXISTS_TAC `rh_pl_fun (rh_cell_support K)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_PROBE_SUPPORTS];
      ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_INDICATOR_WALL; RH_RESONANCE_PROPAGATE_POTENTIAL_LE]];
    (* mul *)
    REPEAT STRIP_TAC THEN
    RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`\P. max (if P IN rh_resonance_propagate_window_band p
                        (rh_resonance_propagate_depth_window q p) 1 h
                then rh_resonance_propagate_potential q p 1 P else &0)
               (rh_pl_fun (rh_cell_support A) P)`;
      `\P. max (if P IN rh_resonance_propagate_window_band p
                        (rh_resonance_propagate_depth_window q p) i h
                then rh_resonance_propagate_potential q p i P else &0)
               (rh_pl_fun (rh_cell_support B) P)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MONO2 THEN
      MAP_EVERY EXISTS_TAC
       [`\P. if P IN rh_resonance_propagate_window_band p
                       (rh_resonance_propagate_depth_window q p) 1 h
             then rh_resonance_propagate_potential q p 1 P else &0`;
        `rh_pl_fun (rh_cell_support A)`] THEN
      ASM_SMT_TAC[RH_RESONANCE_PROBE_SUPPORTS];
      RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MONO2 THEN
      MAP_EVERY EXISTS_TAC
       [`\P. if P IN rh_resonance_propagate_window_band p
                       (rh_resonance_propagate_depth_window q p) i h
             then rh_resonance_propagate_potential q p i P else &0`;
        `rh_pl_fun (rh_cell_support B)`] THEN
      ASM_SMT_TAC[RH_RESONANCE_PROBE_SUPPORTS];
      MAP_EVERY X_GEN_TAC [`X:real^2`; `Y:real^2`] THEN
      MATCH_MP_TAC RH_RESONANCE_PROPAGATE_VIA_SMALL THEN
      EXISTS_TAC `p:num#real` THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_POTENTIAL_LE];
        ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY;
                     REAL_ARITH `&0 <= b ==> &0 <= max a b`];
        ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY;
                     REAL_ARITH `&0 <= b ==> &0 <= max a b`];
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`X:real^2`; `Y:real^2`]) THEN
        ASM_REWRITE_TAC[rh_resonance_propagate_thin; IN_ELIM_THM] THEN
        ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_POTENTIAL_SUCC]]];
    (* bit *)
    REPEAT STRIP_TAC THEN
    RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`rh_pl_fun (rh_cell_support K)`;
      `\P. max (if P IN rh_resonance_propagate_window_band p
                        (rh_resonance_propagate_depth_window q p) i h
                then rh_resonance_propagate_potential q p i P else &0)
               (&0)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_PROBE_SUPPORTS];
      ASM_SMT_TAC[RH_RESONANCE_PROBE_MONO0];
      MAP_EVERY X_GEN_TAC [`X:real^2`; `Y:real^2`] THEN
      MATCH_MP_TAC RH_RESONANCE_PROPAGATE_VIA_SMALL THEN
      EXISTS_TAC `p:num#real` THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_POTENTIAL_LE];
        ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY];
        REAL_ARITH_TAC;
        STRIP_TAC THEN
        ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WIDE_STEP; rh_resonance_propagate_thin;
          IN_ELIM_THM] THEN
        ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_POTENTIAL_SHIFT]]]]);;

let RH_RESONANCE_PROBE_SEED_BASE_EQ = prove
 (`!q (p:num#real).
        rh_resonance_params_seed_base q p =
        (\P. if P IN rh_resonance_propagate_window_band p
                       (rh_resonance_propagate_depth_window q p) 1 0
             then rh_resonance_propagate_potential q p 1 P else &0)`,
  REWRITE_TAC[FUN_EQ_THM; rh_resonance_params_seed_base; rh_resonance_propagate_window_band;
    IN_ELIM_THM; rh_resonance_propagate_window_trims; rh_resonance_propagate_depth_window;
    rh_resonance_propagate_potential; IN_REAL_INTERVAL; REAL_DIV_1; REAL_MUL_LZERO; REAL_ADD_RID;
    REAL_SUB_RZERO; REAL_MUL_LID]);;

let RH_RESONANCE_PROBE_SEED = prove
 (`!q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (rh_resonance_params_seed_base q p))
        ==> rh_resonance_setup_seeded q p V n s iota has`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_setup_seeded] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `p:num#real`; `rh_resonance_propagate_depth_window q p`;
    `V:(real^2)view`; `integer_mod_ring q`;
    `\i (x:idx->int) U. (has:A->(real^2->real)->bool)
        ((iota:(idx->int)->A) (RESTRICTION (rh_view_carrier (V:(real^2)view)) x))
        (\P. if P IN U then rh_resonance_propagate_potential q p i P
             else &0)`;
    `n:num`; `s:(int)rh_resonance_setup`; `i:num`; `h:num`;
    `x:num->idx->int`] RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_DEPTH_WINDOW; RH_RESONANCE_PROBE_PROBING] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_PROBE_SEED_BASE_EQ]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MONO0 THEN
  EXISTS_TAC `\P. if P IN rh_resonance_propagate_window_band p
                   (rh_resonance_propagate_depth_window q p) i h
         then rh_resonance_propagate_potential q p i P else &0` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED]; ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN REWRITE_TAC[rh_resonance_params_seed_dep] THEN
  COND_CASES_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `(P:real^2) IN rh_resonance_propagate_window_band p
                   (rh_resonance_propagate_depth_window q p) i h`
  (fun th -> REWRITE_TAC[th; rh_resonance_propagate_potential]) THENL
   [REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_DEPTH_WINDOW_TRIMS; IN_REAL_INTERVAL];
    REAL_ARITH_TAC]);;

let RH_RESONANCE_PROBE_BASE = prove
 (`!q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has (X:real->real).
        prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!t u. X t - X u <= rh_resonance_params_b p pow 4 * abs(t - u)) /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (\P. rh_resonance_params_c p * X (P$1)))
        ==> !j. j < n
                ==> has (iota (RESTRICTION (rh_view_carrier V)
                                           (rh_resonance_setup_b s j)))
                        (\P. (rh_resonance_params_c p *
                              &(rh_resonance_params_k p)) *
                             X (P$1 / &(rh_resonance_params_k p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_setup]) THEN
  SUBGOAL_THEN
   `!l e. l < n /\ e IN rh_view_carrier (V:(real^2)view)
          ==> rh_resonance_setup_y (s:(int)rh_resonance_setup) l e IN
              ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(has:A->(real^2->real)->bool) ((iota:(idx->int)->A) (RESTRICTION (rh_view_carrier (V:(real^2)view))
                (rh_resonance_setup_b (s:(int)rh_resonance_setup) j)))
        (\P:real^2. rh_resonance_params_c p * (X:real->real) (P$1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
   `RESTRICTION (rh_view_carrier (V:(real^2)view)) (rh_resonance_setup_b s j) =
    RESTRICTION (rh_view_carrier V)
      (\e. ring_sum (integer_mod_ring q) {l | l < n}
             (\l. ring_mul (integer_mod_ring q)
                    (rh_resonance_perm_entry (integer_mod_ring q)
                       (rh_resonance_setup_ctrl (s:(int)rh_resonance_setup))
                       j l e)
                    (rh_resonance_setup_y s l e)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION; rh_resonance_setup_b] THEN
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_SCRAMBLE_SUM];
    ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RH_RESONANCE_PERM_ENTRY_IN]; ALL_TAC] THEN
    RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`rh_pl_fun (rh_cell_support (rh_resonance_params_s p))`;
      `\P:real^2. rh_resonance_params_c p * (X:real->real) (P$1)`] THEN
    ASM_SIMP_TAC[RH_RESONANCE_PERM_ENTRY_IN; ETA_AX] THEN CONJ_TAC THENL
     [RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_SUPPORTS THEN
      ASM_REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_PERM_ENTRY_IN] THEN
      MP_TAC(ISPECL [`rh_view_center (V:(real^2)view)`;
                     `rh_resonance_params_s (p:num#real)`;
                     `rh_resonance_setup_ctrl (s:(int)rh_resonance_setup)`;
                     `\pi:num->num. if l = inverse pi j
                                    then ring_1 (integer_mod_ring q)
                                    else ring_0 (integer_mod_ring q)`]
                    RH_VIEW_HOLDS_ON_MAP) THEN
      ASM_REWRITE_TAC[rh_resonance_perm_entry];
      MAP_EVERY X_GEN_TAC [`U:real^2`; `W:real^2`] THEN
      MP_TAC(SPECL [`q:num`; `p:num#real`; `X:real->real`;
                    `rh_resonance_params_s (p:num#real)`; `U:real^2`;
                    `W:real^2`; `&1`] RH_RESONANCE_PROPAGATE_LIPSCHITZ_SHIFT) THEN
      ASM_SMT_TAC[rh_resonance_propagate_wide;
                  RH_RESONANCE_PARAMS_S_HORIZONTAL]];
    ALL_TAC] THEN
  (* the power rule at k = q EXP a; the signal is fixed by the power *)
  SUBGOAL_THEN `?a. rh_resonance_params_k (p:num#real) = q EXP a`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_resonance_params]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> rh_resonance_setup_b (s:(int)rh_resonance_setup) j e IN
            ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_setup_b; rh_resonance_scramble; PERMUTES_IN_IMAGE; PERMUTES_INVERSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
    `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`;
    `(iota:(idx->int)->A) (RESTRICTION (rh_view_carrier (V:(real^2)view))
        (rh_resonance_setup_b (s:(int)rh_resonance_setup) j))`;
    `\P:real^2. rh_resonance_params_c p * (X:real->real) (P$1)`;
    `a:num`] RH_PROBES_DEPTH_HAS_POW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PROBE_IOTA_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (r:A ring)
      ((iota:(idx->int)->A) (RESTRICTION (rh_view_carrier (V:(real^2)view))
         (rh_resonance_setup_b (s:(int)rh_resonance_setup) j)))
      (q EXP a) =
    iota (RESTRICTION (rh_view_carrier V) (rh_resonance_setup_b s j))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPECL
     [`RESTRICTION (rh_view_carrier (V:(real^2)view))
         (rh_resonance_setup_b (s:(int)rh_resonance_setup) j)`;
      `q EXP a`] o
      MATCH_MP RING_HOMOMORPHISM_POW o MATCH_MP RH_RESONANCE_PROBE_HOM) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_PROBE_RESTRICT_IN THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[RH_RESONANCE_PROBE_RESTRICT_POW; RESTRICTION_EXTENSION;
                                 RH_RESONANCE_PROBE_FERMAT];
    ALL_TAC] THEN
  DISCH_TAC THEN RH_RESONANCE_PROBE_ASM_TAC RH_RESONANCE_PROBE_MONO THEN
                 EXISTS_TAC `\P:real^2. &q pow a *
                (rh_resonance_params_c p * (X:real->real)
                   ((inv(&q pow a) % P)$1))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:real^2` THEN
  ASM_SMT_TAC[VECTOR_MUL_COMPONENT; REAL_OF_NUM_POW; real_div]);;

let RH_RESONANCE_PROBE_PROPAGATION = prove
 (`!aty:A->bool.
    (!q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has
      (X:real->real).
        prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!t u. X t - X u <= rh_resonance_params_b p pow 4 * abs(t - u)) /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (\P. rh_resonance_params_c p * X (P$1)))
        ==> !j. j < n
                ==> has (iota (RESTRICTION (rh_view_carrier V)
                                           (rh_resonance_setup_b s j)))
                        (\P. (rh_resonance_params_c p *
                              &(rh_resonance_params_k p)) *
                             X (P$1 / &(rh_resonance_params_k p)))) /\
    (!q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (rh_resonance_params_seed_base q p))
        ==> rh_resonance_setup_seeded q p V n s iota has)`,
  GEN_TAC THEN
  CONJ_TAC THEN ASM_SMT_TAC[RH_RESONANCE_PROBE_BASE; RH_RESONANCE_PROBE_SEED]);;
