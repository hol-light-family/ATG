(* ========================================================================= *)
(* Budgets, strips (window profiles within an energy budget) with their      *)
(* area and the predicates beal_jets_strip_flat, _low, _gate, _chord;        *)
(* coefficient maps (maps inducing a ring homomorphism on germs) and their   *)
(* multiplier action; the interpolation property beal_jets_curved; and       *)
(* frames: a sequence of finite rings with a literal map from the global     *)
(* integers, a coefficient action of a prism, main and ghost profile         *)
(* probes.                                                                   *)
(*                                                                           *)
(*   b:beal_budget = real#num#num  a budget, the triple (energy,shifts,n),   *)
(*                                 with beal_jets_budget p b                 *)
(*   beal_jets_budget_energy b, _shifts b, _n b                              *)
(*                                 its components                            *)
(*   beal_jets_period p D          a fundamental band for log-period log p   *)
(*   g:real->real                  a strip, with beal_jets_strip b g         *)
(*   beal_jets_strip_area g        its normalized mass                       *)
(*   beal_jets_strip_flat g D t    constant height on a band, zero elsewhere *)
(*   beal_jets_strip_low g E       energy bound                              *)
(*   beal_jets_strip_gate a g1 g2 g                                          *)
(*                                 energy condition                          *)
(*   beal_jets_strip_chord t f g h h = (1 - t) f + t g at r > 0, t in [0,1]  *)
(*   C:R->I->idx                   a coefficient map, with                   *)
(*                                 beal_jets_coeff u r X C (r:R ring,        *)
(*                                 X:I->(idx)ring)                           *)
(*   beal_jets_coeff_act X C a : I->idx->idx                                 *)
(*                                 its multiplier action                     *)
(*   beal_jets_curved b L si X P   the interpolation property                *)
(*                                 (P:(real->real)->beal_probe, X a family   *)
(*                                 of groups)                                *)
(*   tt:beal_frame                 a frame, the tuple (X,literal,C,F,ghost), *)
(*                                 with beal_jets_frame L k p av P b tt      *)
(*   beal_jets_frame_x tt, _literal tt, _c tt, _f tt, _ghost tt              *)
(*                                 its components                            *)
(* Theorems, all proved by unfolding: the conjuncts of the four predicates   *)
(* (BEAL_JETS_BUDGET_POS, _BIG, _ENOUGH; BEAL_JETS_STRIP_WIN, _LOW, _OFF;    *)
(* BEAL_JETS_COEFF_REP, _ONE, _ADD, _MUL; BEAL_JETS_FRAME_FINITE, _LITERAL,  *)
(* _C, _COMPATIBLE, _F, _CAP_F, _CEIL_F, _SUP_F, _COOL_F, _INTERP_F,         *)
(* _SATURATE, _STABLE, _TEICH, _GATE, _GHOST, _GHOST_LE, _GHOST_KILLED,      *)
(* _SUP_GHOST, _INTERP_GHOST, _CAP_GHOST_LE, _LE_CAP_GHOST), the components  *)
(* of explicit tuples (BEAL_JETS_BUDGET_CLAUSES, BEAL_JETS_FRAME_CLAUSES),   *)
(* and BEAL_JETS_FRAME_GROUPS (the additive groups of the frame rings are a  *)
(* family of finite abelian groups).                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The prime is p:num; prime p is a hypothesis of the statements about     *)
(*   budgets and frames (it is part of beal_pabs p av and so of the prism),  *)
(*   never a conjunct of the predicates of this file.                        *)
(* - A budget is a tuple with a validity predicate. In it log(&p) has a      *)
(*   positive argument for a prime.                                          *)
(* - A strip is a function g:real->real with beal_jets_strip b g, and        *)
(*   equality of strips is equality of functions (the third conjunct fixes   *)
(*   the values at r <= 0). The window condition is beal_prof_window (&0) g  *)
(*   (Beal/beal_profile_radial.ml). A quantifier over strips is a            *)
(*   quantifier over functions with the hypothesis beal_jets_strip b g.      *)
(*   beal_jets_strip_area g is the integral against the logarithmic Haar     *)
(*   measure, beal_meas_integral_on beal_prof_log_haar (:real) g (0 if not   *)
(*   integrable; a strip is integrable: BEAL_JETS_STRIP_INTEGRAL of          *)
(*   Beal/beal_jet_bounds_strip.ml). beal_jets_strip_flat, _low, _gate,      *)
(*   _chord are predicates on functions and do not mention the budget.       *)
(* - A coefficient map: r:R ring (type variable R), X:I->(idx)ring a family  *)
(*   of commutative rings on codes, u the net; the map is C:R->I->idx,       *)
(*   typed on the carrier of r; the three laws hold eventually along u, for  *)
(*   arguments in the carrier of r. beal_jets_coeff_act X C a i is the       *)
(*   multiplier \x. ring_mul (X i) (C a i) x, an additive map of             *)
(*   ring_additive_group (X i).                                              *)
(* - beal_jets_curved: L:beal_series, X:I->(idx)group a family of finite     *)
(*   abelian groups (for a frame: \i. ring_additive_group (X i)), P a        *)
(*   family of bounded probes indexed by strips; the reading of P f at x is  *)
(*   beal_pc_probe_read L si X (\i. beal_cone_env_atom si (Y i)) (P f) x     *)
(*   (a bounded probe is its raw probe); the quantifier over all families Y  *)
(*   of finite nonempty sets is over Y:I->idx->bool, and x:I->idx->idx maps  *)
(*   Y i into the carrier of X i.                                            *)
(* - A frame is the tuple tt = (X,literal,C,F,ghost) : beal_frame (type      *)
(*   variables I, A of the series, K, R of the prism), X:I->(idx)ring a      *)
(*   family of finite commutative rings, with the validity predicate         *)
(*   beal_jets_frame L k p av P b tt whose conjuncts are the typing of the   *)
(*   components and the conditions on them. A frame is written tt (T is a    *)
(*   HOL constant).                                                          *)
(*   k:K ring is the number field, P:beal_prism the prism with               *)
(*   beal_jets_prism k p av P (Beal/beal_jets_prism.ml), av the absolute     *)
(*   value above p (the f of that file; here f, g, h are strips): the frame  *)
(*   uses beal_jets_prism_ring P, beal_jets_prism_of P,                      *)
(*   beal_jets_prism_is_teich P, beal_jets_prism_w p av P s c,               *)
(*   beal_jets_prism_eta P s; a slot is s IN beal_jets_slot k (pairs         *)
(*   (shift,branch)).                                                        *)
(*   The residue ring of the integers of k modulo p^n is the ring on codes   *)
(*   beal_stap_mod_ring k (p EXP n), with the residue map                    *)
(*   beal_stap_mod_map k (p EXP n) a                                         *)
(*   (Beal/beal_sector_tap_support_mod_o.ml: the same ring as in every       *)
(*   probe with residue values); literal i is a ring homomorphism from it.   *)
(*   beal_jets_frame_f tt si g and beal_jets_frame_ghost tt s si g are       *)
(*   bounded probes: beal_pc_b_probe L si (\i. ring_additive_group (X i))    *)
(*   (Beal/beal_jet_bounds_bounded_probes.ml), with beal_pc_b_probe_cap,     *)
(*   _ceil, _cool, _pull, _tap, _bot; the order and the supremum of probes   *)
(*   are beal_pc_probe_le and beal_pc_probe_sup; that a world has a value    *)
(*   of a probe is beal_pc_world_has W P x; the product of world values in   *)
(*   the rings is pointwise. The degree of the number field is               *)
(*   extension_degree (subfield_generated k {},k) I.                         *)
(* - Not normalized: the functions F, ghost, literal, C are constrained on   *)
(*   strips, on slots, on the carriers; nothing is said elsewhere. The       *)
(*   predicates do not contain the validity of their parameters (the series  *)
(*   L, the prism P, the budget b): statements have beal_pc_series L,        *)
(*   beal_jets_prism k p av P, beal_jets_budget p b.                         *)
(* - The typing is explicit: the strips of every condition                   *)
(*   (beal_jets_strip b), the slots (s IN beal_jets_slot k), the integers a  *)
(*   of k in the condition of BEAL_JETS_FRAME_COMPATIBLE, the sequence x of  *)
(*   _STABLE in the carriers. The worlds and values of _GATE need nothing:   *)
(*   its two hypotheses beal_pc_world_has are normalized.                    *)
(* - BEAL_JETS_FRAME_SATURATE: the tap on the constant alphabet is           *)
(*   beal_pc_b_probe_tap L si (ring_additive_group (beal_stap_mod_ring ..))  *)
(*   t, and the pull along literal is a probe on that alphabet.              *)
(* Inputs: Beal/beal_profile_band.ml (beal_band_up; through it               *)
(* beal_prof_window, the logarithmic Haar measure and the measure library),  *)
(* Beal/beal_residue.ml and the support file                                 *)
(* Beal/beal_sector_tap_support_mod_o.ml (the residue ring on codes),        *)
(* Beal/beal_angle.ml, Beal/beal_jet_bounds_bounded_probes_b.ml (bounded     *)
(* probes; it loads the public constants and laws of the probe calculus),    *)
(* Beal/beal_jets_prism.ml.                                                  *)
(* Arithmetic priority: real. The natural-number binders p, d are fixed by   *)
(* the constants or annotated.                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_band.ml";;
needs "Beal/beal_residue.ml";;
needs "Beal/beal_sector_tap_support_mod_o.ml";;
needs "Beal/beal_angle.ml";;
needs "Beal/beal_jet_bounds_bounded_probes_b.ml";;
needs "Beal/beal_jets_prism.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Budgets and periods.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The type of a budget: the triple (energy, shifts, n) *)
new_type_abbrev("beal_budget",`:real#num#num`);;

let beal_jets_budget_energy = new_definition
 `beal_jets_budget_energy (b:beal_budget) = FST b`;;

let beal_jets_budget_shifts = new_definition
 `beal_jets_budget_shifts (b:beal_budget) = FST(SND b)`;;

let beal_jets_budget_n = new_definition
 `beal_jets_budget_n (b:beal_budget) = SND(SND b)`;;

(* The components of an explicit budget *)
let BEAL_JETS_BUDGET_CLAUSES = prove
 (`!(e:real) (s:num) (n:num).
        beal_jets_budget_energy (e,s,n) = e /\
        beal_jets_budget_shifts (e,s,n) = s /\
        beal_jets_budget_n (e,s,n) = n`,
  REWRITE_TAC[beal_jets_budget_energy; beal_jets_budget_shifts;
              beal_jets_budget_n]);;

(* A budget for the prime p: how much energy (relative frequency times       *)
(* profile height), how many shifts by p, and what precision (as a power of  *)
(* p); the conjuncts are BEAL_JETS_BUDGET_POS, _BIG, _ENOUGH                 *)
let beal_jets_budget = new_definition
 `beal_jets_budget (p:num) (b:beal_budget) <=>
    &0 < beal_jets_budget_energy b /\
    4 <= beal_jets_budget_n b /\
    (?d. d <= beal_jets_budget_n b /\
         &p pow (beal_jets_budget_shifts b) * beal_jets_budget_energy b <=
         &d * log(&p) /\
         (p EXP d * FACT d) divides beal_jets_budget_n b)`;;

let BEAL_JETS_BUDGET_POS = prove
 (`!(p:num) (b:beal_budget).
        beal_jets_budget p b
        ==> &0 < beal_jets_budget_energy b`,
  SIMP_TAC[beal_jets_budget]);;

let BEAL_JETS_BUDGET_BIG = prove
 (`!(p:num) (b:beal_budget).
        beal_jets_budget p b
        ==> 4 <= beal_jets_budget_n b`,
  SIMP_TAC[beal_jets_budget]);;

let BEAL_JETS_BUDGET_ENOUGH = prove
 (`!(p:num) (b:beal_budget).
        beal_jets_budget p b
        ==> (?d. d <= beal_jets_budget_n b /\
                 &p pow (beal_jets_budget_shifts b) * beal_jets_budget_energy b <=
                 &d * log(&p) /\
                 (p EXP d * FACT d) divides beal_jets_budget_n b)`,
  ASM_SMT_TAC[beal_jets_budget]);;
(* Rectangular fundamental band for log-period log p *)
let beal_jets_period = new_definition
 `beal_jets_period (p:num) (D:beal_band) <=>
    beal_band_hi D = &p * beal_band_lo D`;;

(* ------------------------------------------------------------------------- *)
(* Strips.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* A strip for the budget b: window profile (at floor zero, in relative      *)
(* frequency) respecting the energy budget, normalized to zero at            *)
(* nonpositive frequencies. The conjuncts are BEAL_JETS_STRIP_WIN, _LOW,     *)
(* _OFF                                                                      *)
let beal_jets_strip = new_definition
 `beal_jets_strip (b:beal_budget) (g:real->real) <=>
    beal_prof_window (&0) g /\
    (!r. &0 < r ==> r * g r <= beal_jets_budget_energy b) /\
    (!r. r <= &0 ==> g r = &0)`;;

let BEAL_JETS_STRIP_WIN = prove
 (`!(b:beal_budget) (g:real->real).
        beal_jets_strip b g
        ==> beal_prof_window (&0) g`,
  SIMP_TAC[beal_jets_strip]);;

let BEAL_JETS_STRIP_LOW = prove
 (`!(b:beal_budget) (g:real->real).
        beal_jets_strip b g
        ==> (!r. &0 < r ==> r * g r <= beal_jets_budget_energy b)`,
  SIMP_TAC[beal_jets_strip]);;

let BEAL_JETS_STRIP_OFF = prove
 (`!(b:beal_budget) (g:real->real).
        beal_jets_strip b g
        ==> (!r. r <= &0 ==> g r = &0)`,
  SIMP_TAC[beal_jets_strip]);;
(* Normalized mass *)
let beal_jets_strip_area = new_definition
 `beal_jets_strip_area (g:real->real) =
    beal_meas_integral_on beal_prof_log_haar (:real) g`;;

(* Constant height on a band, zero elsewhere *)
let beal_jets_strip_flat = new_definition
 `beal_jets_strip_flat (g:real->real) (D:beal_band) (t:real) <=>
    &0 <= t /\ (!r. &0 < r ==> g r = beal_band_up D (&0) t r)`;;

(* Energy bound *)
let beal_jets_strip_low = new_definition
 `beal_jets_strip_low (g:real->real) (E:real) <=>
    !r. &0 < r ==> r * g r <= E`;;

(* Energy condition, for all radii in the indicated ratio range              *)
let beal_jets_strip_gate = new_definition
 `beal_jets_strip_gate (a:beal_angle) (g1:real->real) (g2:real->real)
                       (g:real->real) <=>
    !r1 r2 r.
        &0 < r /\ r1 + r2 = r /\
        r1 IN real_interval[(&1 - beal_angle_eta a) / &2 * r,
                            (&1 + beal_angle_eta a) / &2 * r] /\
        r2 IN real_interval[(&1 - beal_angle_eta a) / &2 * r,
                            (&1 + beal_angle_eta a) / &2 * r]
        ==> r * g r <= r1 * g1 r1 + r2 * g2 r2`;;

let beal_jets_strip_chord = new_definition
 `beal_jets_strip_chord (t:real) (f:real->real) (g:real->real)
                        (h:real->real) <=>
    t IN real_interval[&0,&1] /\
    (!r. &0 < r ==> h r = (&1 - t) * f r + t * g r)`;;

(* ------------------------------------------------------------------------- *)
(* Coefficient maps.                                                         *)
(* ------------------------------------------------------------------------- *)

(* A coefficient map: a map inducing a ring homomorphism on germs.           *)
let beal_jets_coeff = new_definition
 `beal_jets_coeff (u:(I)net) (r:R ring) (X:I->(idx)ring) (C:R->I->idx) <=>
    (!a i. a IN ring_carrier r ==> C a i IN ring_carrier (X i)) /\
    eventually (\i. C (ring_1 r) i = ring_1 (X i)) u /\
    (!a b. a IN ring_carrier r /\ b IN ring_carrier r
           ==> eventually
                (\i. C (ring_add r a b) i = ring_add (X i) (C a i) (C b i))
                u) /\
    (!a b. a IN ring_carrier r /\ b IN ring_carrier r
           ==> eventually
                (\i. C (ring_mul r a b) i = ring_mul (X i) (C a i) (C b i))
                u)`;;

(* the typing of a coefficient map *)
let BEAL_JETS_COEFF_REP = prove
 (`!(u:(I)net) (r:R ring) X C.
        beal_jets_coeff u r X C
        ==> (!a i. a IN ring_carrier r ==> C a i IN ring_carrier (X i))`,
  SIMP_TAC[beal_jets_coeff]);;

let BEAL_JETS_COEFF_ONE = prove
 (`!(u:(I)net) (r:R ring) X C.
        beal_jets_coeff u r X C
        ==> eventually (\i. C (ring_1 r) i = ring_1 (X i)) u`,
  SIMP_TAC[beal_jets_coeff]);;

let BEAL_JETS_COEFF_ADD = prove
 (`!(u:(I)net) (r:R ring) X C.
        beal_jets_coeff u r X C
        ==> (!a b. a IN ring_carrier r /\ b IN ring_carrier r
                   ==> eventually
                        (\i. C (ring_add r a b) i = ring_add (X i) (C a i) (C b i))
                        u)`,
  ASM_SMT_TAC[beal_jets_coeff]);;

let BEAL_JETS_COEFF_MUL = prove
 (`!(u:(I)net) (r:R ring) X C.
        beal_jets_coeff u r X C
        ==> (!a b. a IN ring_carrier r /\ b IN ring_carrier r
                   ==> eventually
                        (\i. C (ring_mul r a b) i = ring_mul (X i) (C a i) (C b i))
                        u)`,
  ASM_SMT_TAC[beal_jets_coeff]);;
(* Multiplier action *)
let beal_jets_coeff_act = new_definition
 `beal_jets_coeff_act (X:I->(idx)ring) (C:R->I->idx) (a:R) =
    \i x. ring_mul (X i) (C a i) x`;;

(* ------------------------------------------------------------------------- *)
(* The interpolation property.                                               *)
(* ------------------------------------------------------------------------- *)

(* Interpolation property, tested on readings in atomic alphabets            *)
let beal_jets_curved = new_definition
 `beal_jets_curved (b:beal_budget) (L:beal_series) (si:beal_sector)
                   (X:I->(idx)group) (P:(real->real)->beal_probe) <=>
    !t f g h.
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_chord t f g h
        ==> !(Y:I->idx->bool) x.
                (!i. FINITE (Y i) /\ ~(Y i = {})) /\
                (!i y. y IN Y i ==> x i y IN group_carrier (X i))
                ==> beal_pc_read_interp L (\i. beal_cone_env_atom si (Y i)) t
                      (beal_pc_probe_read L si X
                         (\i. beal_cone_env_atom si (Y i)) (P f) x)
                      (beal_pc_probe_read L si X
                         (\i. beal_cone_env_atom si (Y i)) (P g) x)
                      (beal_pc_probe_read L si X
                         (\i. beal_cone_env_atom si (Y i)) (P h) x)`;;

(* ------------------------------------------------------------------------- *)
(* Frames.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The type of a frame: (X, literal, C, F, ghost) *)
new_type_abbrev("beal_frame",
 `:(I->(idx)ring)#(I->idx->idx)#(R->I->idx)#
   (beal_sector->(real->real)->beal_probe)#
   (num#(K->complex)->beal_sector->(real->real)->beal_probe)`);;

(* The rings of a frame *)
let beal_jets_frame_x = new_definition
 `beal_jets_frame_x (tt:beal_frame) = FST tt`;;

let beal_jets_frame_literal = new_definition
 `beal_jets_frame_literal (tt:beal_frame) = FST(SND tt)`;;

let beal_jets_frame_c = new_definition
 `beal_jets_frame_c (tt:beal_frame) = FST(SND(SND tt))`;;

(* Main profile reading *)
let beal_jets_frame_f = new_definition
 `beal_jets_frame_f (tt:beal_frame) = FST(SND(SND(SND tt)))`;;

(* Ghost, giving the ordinary window on literal arguments (identification    *)
(* required separately); only at shifts <= the budget                        *)
let beal_jets_frame_ghost = new_definition
 `beal_jets_frame_ghost (tt:beal_frame) = SND(SND(SND(SND tt)))`;;

(* The components of an explicit frame *)
let BEAL_JETS_FRAME_CLAUSES = prove
 (`!(X:I->(idx)ring) (lit:I->idx->idx) (C:R->I->idx)
    (ff:beal_sector->(real->real)->beal_probe)
    (gh:num#(K->complex)->beal_sector->(real->real)->beal_probe).
        beal_jets_frame_x (X,lit,C,ff,gh) = X /\
        beal_jets_frame_literal (X,lit,C,ff,gh) = lit /\
        beal_jets_frame_c (X,lit,C,ff,gh) = C /\
        beal_jets_frame_f (X,lit,C,ff,gh) = ff /\
        beal_jets_frame_ghost (X,lit,C,ff,gh) = gh`,
  REWRITE_TAC[beal_jets_frame_x; beal_jets_frame_literal; beal_jets_frame_c;
              beal_jets_frame_f; beal_jets_frame_ghost]);;

(* A frame: finite ring sequence with a literal map (global integers),       *)
(* coefficient action (prism), main and ghost profile probes. The            *)
(* conjuncts, in the order of their projections: BEAL_JETS_FRAME_FINITE,     *)
(* _LITERAL, _C (the typing of literal and of C), _COMPATIBLE, _F (the       *)
(* typing of F), _CAP_F, _CEIL_F, _SUP_F, _COOL_F, _INTERP_F, _SATURATE      *)
(* (saturation on the literal ring, for a rectangular fundamental period;    *)
(* only tiny energy is needed), _STABLE, _TEICH, _GATE, _GHOST (the typing   *)
(* of ghost), _GHOST_LE, _GHOST_KILLED, _SUP_GHOST, _INTERP_GHOST,           *)
(* _CAP_GHOST_LE, _LE_CAP_GHOST.                                             *)
let beal_jets_frame = new_definition
 `beal_jets_frame (L:beal_series) (k:K ring) (p:num) (av:complex->real)
                  (P:beal_prism) (b:beal_budget) (tt:beal_frame) <=>
    (!i. FINITE (ring_carrier (beal_jets_frame_x tt i))) /\
    (!i. ring_homomorphism
           (beal_stap_mod_ring k (p EXP beal_jets_budget_n b),
            beal_jets_frame_x tt i)
           (beal_jets_frame_literal tt i)) /\
    beal_jets_coeff (FST L) (beal_jets_prism_ring P) (beal_jets_frame_x tt)
                    (beal_jets_frame_c tt) /\
    (!a. a IN ring_carrier (ring_of_integers k)
         ==> eventually
              (\i. beal_jets_frame_c tt (beal_jets_prism_of P a) i =
                   beal_jets_frame_literal tt i
                     (beal_stap_mod_map k (p EXP beal_jets_budget_n b) a))
              (FST L)) /\
    (!si g.
        beal_jets_strip b g
        ==> beal_pc_b_probe L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si g)) /\
    (!si g.
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si g) =
            &(beal_jets_budget_n b) *
            (&(extension_degree (subfield_generated k {},k) I) *
             beal_jets_strip_area g)) /\
    (!si g t.
        beal_jets_strip b g /\ (!r. &0 < r ==> g r <= t)
        ==> beal_pc_b_probe_ceil L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si g) t) /\
    (!si f g h.
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        (!r. &0 < r ==> h r = max (f r) (g r))
        ==> beal_jets_frame_f tt si h =
            beal_pc_probe_sup (beal_jets_frame_f tt si f)
                              (beal_jets_frame_f tt si g)) /\
    (!si f g t.
        beal_jets_strip b f /\ beal_jets_strip b g /\ &0 <= t /\
        (!r. &0 < r ==> g r = max (&0) (f r - t))
        ==> beal_pc_b_probe_cool L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si f) t =
            beal_jets_frame_f tt si g) /\
    (!si. beal_jets_curved b L si
            (\i. ring_additive_group (beal_jets_frame_x tt i))
            (beal_jets_frame_f tt si)) /\
    (!si g D t.
        beal_jets_strip b g /\ beal_jets_period p D /\
        beal_jets_strip_flat g D t /\ beal_jets_strip_low g (log(&p))
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group
                     (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si g) (beal_jets_frame_literal tt) =
            beal_pc_b_probe_tap L si
              (ring_additive_group
                 (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              t) /\
    (!si g x.
        beal_jets_strip b g /\
        (!i. x i IN ring_carrier (beal_jets_frame_x tt i))
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_f tt si g)
                 (\i y. ring_mul (beal_jets_frame_x tt i) (x i) y))
              (beal_jets_frame_f tt si g)) /\
    (!si c s f g.
        beal_jets_strip b f /\ beal_jets_strip b g /\
        s IN beal_jets_slot k /\
        beal_jets_prism_is_teich P c /\
        ~(c = ring_0 (beal_jets_prism_ring P)) /\
        (!r. &0 < r
             ==> g r = max (&0) (f r - beal_jets_prism_w p av P s c / r))
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si f)
              (beal_jets_coeff_act (beal_jets_frame_x tt)
                                   (beal_jets_frame_c tt) c) =
            beal_jets_frame_f tt si g) /\
    (!a f g h W x y.
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate a f g h /\
        beal_pc_world_has W (beal_jets_frame_f tt (beal_angle_left a) f) x /\
        beal_pc_world_has W (beal_jets_frame_f tt (beal_angle_right a) g) y
        ==> beal_pc_world_has W
              (beal_pc_probe_focus L (beal_angle_mid a)
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_f tt (beal_angle_mid a) h)
                 (beal_angle_all a) (vec 0))
              (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w))) /\
    (!s si g.
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_pc_b_probe L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_ghost tt s si g)) /\
    (!s si g.
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_ghost tt s si g)
                             (beal_jets_frame_f tt si g)) /\
    (!s si g.
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_ghost tt s si g)
              (beal_jets_coeff_act (beal_jets_frame_x tt)
                                   (beal_jets_frame_c tt)
                                   (beal_jets_prism_eta P s)) =
            beal_pc_b_probe_bot L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))) /\
    (!s si f g h.
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        (!r. &0 < r ==> h r = max (f r) (g r))
        ==> beal_jets_frame_ghost tt s si h =
            beal_pc_probe_sup (beal_jets_frame_ghost tt s si f)
                              (beal_jets_frame_ghost tt s si g)) /\
    (!s si.
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b
        ==> beal_jets_curved b L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_ghost tt s si)) /\
    (!s si g.
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_ghost tt s si g) <=
            beal_jets_strip_area g) /\
    (!s si g D t.
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\ beal_jets_period p D /\
        beal_jets_strip_flat g D t /\
        beal_jets_strip_low g (log(&p) / &p pow (FST s))
        ==> beal_jets_strip_area g <=
            beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_ghost tt s si g))`;;

let BEAL_JETS_FRAME_FINITE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!i. FINITE (ring_carrier (beal_jets_frame_x tt i)))`,
  SIMP_TAC[beal_jets_frame]);;

(* the typing of literal *)
let BEAL_JETS_FRAME_LITERAL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!i. ring_homomorphism
                   (beal_stap_mod_ring k (p EXP beal_jets_budget_n b),
                    beal_jets_frame_x tt i)
                   (beal_jets_frame_literal tt i))`,
  ASM_SMT_TAC[beal_jets_frame]);;

(* the typing of C *)
let BEAL_JETS_FRAME_C = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> beal_jets_coeff (FST L) (beal_jets_prism_ring P) (beal_jets_frame_x tt)
                            (beal_jets_frame_c tt)`,
  SIMP_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_COMPATIBLE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!a. a IN ring_carrier (ring_of_integers k)
                 ==> eventually
                      (\i. beal_jets_frame_c tt (beal_jets_prism_of P a) i =
                           beal_jets_frame_literal tt i
                             (beal_stap_mod_map k (p EXP beal_jets_budget_n b) a))
                      (FST L))`,
  ASM_SMT_TAC[beal_jets_frame]);;

(* the typing of F *)
let BEAL_JETS_FRAME_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si g.
                beal_jets_strip b g
                ==> beal_pc_b_probe L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_f tt si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_CAP_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si g.
                beal_jets_strip b g
                ==> beal_pc_b_probe_cap L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_f tt si g) =
                    &(beal_jets_budget_n b) *
                    (&(extension_degree (subfield_generated k {},k) I) *
                     beal_jets_strip_area g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_CEIL_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si g t.
                beal_jets_strip b g /\ (!r. &0 < r ==> g r <= t)
                ==> beal_pc_b_probe_ceil L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_f tt si g) t)`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_SUP_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si f g h.
                beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
                (!r. &0 < r ==> h r = max (f r) (g r))
                ==> beal_jets_frame_f tt si h =
                    beal_pc_probe_sup (beal_jets_frame_f tt si f)
                                      (beal_jets_frame_f tt si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_COOL_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si f g t.
                beal_jets_strip b f /\ beal_jets_strip b g /\ &0 <= t /\
                (!r. &0 < r ==> g r = max (&0) (f r - t))
                ==> beal_pc_b_probe_cool L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_f tt si f) t =
                    beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_INTERP_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si. beal_jets_curved b L si
                    (\i. ring_additive_group (beal_jets_frame_x tt i))
                    (beal_jets_frame_f tt si))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_SATURATE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si g D t.
                beal_jets_strip b g /\ beal_jets_period p D /\
                beal_jets_strip_flat g D t /\ beal_jets_strip_low g (log(&p))
                ==> beal_pc_b_probe_pull L si
                      (\i. ring_additive_group
                             (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_f tt si g) (beal_jets_frame_literal tt) =
                    beal_pc_b_probe_tap L si
                      (ring_additive_group
                         (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                      t)`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_STABLE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si g x.
                beal_jets_strip b g /\
                (!i. x i IN ring_carrier (beal_jets_frame_x tt i))
                ==> beal_pc_probe_le
                      (beal_pc_b_probe_pull L si
                         (\i. ring_additive_group (beal_jets_frame_x tt i))
                         (\i. ring_additive_group (beal_jets_frame_x tt i))
                         (beal_jets_frame_f tt si g)
                         (\i y. ring_mul (beal_jets_frame_x tt i) (x i) y))
                      (beal_jets_frame_f tt si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_TEICH = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!si c s f g.
                beal_jets_strip b f /\ beal_jets_strip b g /\
                s IN beal_jets_slot k /\
                beal_jets_prism_is_teich P c /\
                ~(c = ring_0 (beal_jets_prism_ring P)) /\
                (!r. &0 < r
                     ==> g r = max (&0) (f r - beal_jets_prism_w p av P s c / r))
                ==> beal_pc_b_probe_pull L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_f tt si f)
                      (beal_jets_coeff_act (beal_jets_frame_x tt)
                                           (beal_jets_frame_c tt) c) =
                    beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_GATE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!a f g h W x y.
                beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
                beal_jets_strip_gate a f g h /\
                beal_pc_world_has W (beal_jets_frame_f tt (beal_angle_left a) f) x /\
                beal_pc_world_has W (beal_jets_frame_f tt (beal_angle_right a) g) y
                ==> beal_pc_world_has W
                      (beal_pc_probe_focus L (beal_angle_mid a)
                         (\i. ring_additive_group (beal_jets_frame_x tt i))
                         (beal_jets_frame_f tt (beal_angle_mid a) h)
                         (beal_angle_all a) (vec 0))
                      (\i w. ring_mul (beal_jets_frame_x tt i) (x i w) (y i w)))`,
  ASM_SMT_TAC[beal_jets_frame]);;

(* the typing of ghost *)
let BEAL_JETS_FRAME_GHOST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si g.
                s IN beal_jets_slot k /\ beal_jets_strip b g
                ==> beal_pc_b_probe L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_ghost tt s si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_GHOST_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si g.
                s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
                beal_jets_strip b g
                ==> beal_pc_probe_le (beal_jets_frame_ghost tt s si g)
                                     (beal_jets_frame_f tt si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_GHOST_KILLED = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si g.
                s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
                beal_jets_strip b g
                ==> beal_pc_b_probe_pull L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_ghost tt s si g)
                      (beal_jets_coeff_act (beal_jets_frame_x tt)
                                           (beal_jets_frame_c tt)
                                           (beal_jets_prism_eta P s)) =
                    beal_pc_b_probe_bot L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i)))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_SUP_GHOST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si f g h.
                s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
                beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
                (!r. &0 < r ==> h r = max (f r) (g r))
                ==> beal_jets_frame_ghost tt s si h =
                    beal_pc_probe_sup (beal_jets_frame_ghost tt s si f)
                                      (beal_jets_frame_ghost tt s si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_INTERP_GHOST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si.
                s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b
                ==> beal_jets_curved b L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_ghost tt s si))`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_CAP_GHOST_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si g.
                s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
                beal_jets_strip b g
                ==> beal_pc_b_probe_cap L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_ghost tt s si g) <=
                    beal_jets_strip_area g)`,
  ASM_SMT_TAC[beal_jets_frame]);;

let BEAL_JETS_FRAME_LE_CAP_GHOST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> (!s si g D t.
                s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
                beal_jets_strip b g /\ beal_jets_period p D /\
                beal_jets_strip_flat g D t /\
                beal_jets_strip_low g (log(&p) / &p pow (FST s))
                ==> beal_jets_strip_area g <=
                    beal_pc_b_probe_cap L si
                      (\i. ring_additive_group (beal_jets_frame_x tt i))
                      (beal_jets_frame_ghost tt s si g))`,
  ASM_SMT_TAC[beal_jets_frame]);;
(* The additive groups of the frame rings: a family of finite abelian groups *)
let BEAL_JETS_FRAME_GROUPS = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> beal_pc_groups (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_FINITE; beal_pc_groups; RING_ADDITIVE_GROUP;
    ABELIAN_RING_ADDITIVE_GROUP]);;

type_invention_error := false;;
