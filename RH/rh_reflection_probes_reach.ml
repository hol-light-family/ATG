(* ========================================================================= *)
(* Approximate reach in Bose worlds (the starting point for the              *)
(* realization of radial probe depth). A signal reaches a bound f within e   *)
(* in a Bose system if it is zero or has a read covering the positive part   *)
(* of f up to e; tap reach asks for a tapped read.                           *)
(*                                                                           *)
(*   rh_probes_reach r W x f e         x reaches f within e in W             *)
(*   rh_probes_tap_reach r W x f e     the same with a tapped read           *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_defs.ml): the coefficient ring is           *)
(* r:A ring; a Bose system is W:(A)rh_bose (its validity rh_bose r W is a    *)
(* hypothesis where it is needed); the signals are the elements of           *)
(* rh_bose_signals r W (extensional on the labels, so that x is zero is      *)
(* x = ring_0 (rh_bose_signals r W)); reads, tapped reads and embeddings     *)
(* are rh_bose_read r W, rh_bose_tapped r W, rh_bose_embeds r W V g; the     *)
(* renaming of a signal along g is rh_signal_rename r (rh_bose_l W) g x;     *)
(* the constant signal is rh_signal_c r (rh_bose_l W) z with z in the        *)
(* carrier of r on the labels; the sum of signals is ring_add of the signal  *)
(* ring; the value of a read v:pl at P is rh_pl_fun v P.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_defs.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_probes_reach = new_definition
 `rh_probes_reach (r:A ring) (W:(A)rh_bose) (x:idx->(idx->num)->A)
                  (f:real^2->real) (e:real) <=>
    x = ring_0 (rh_bose_signals r W) \/
    ?v:pl. rh_bose_read r W x v /\
           !P. max (f P) (&0) <= rh_pl_fun v P + e`;;

let RH_PROBES_REACH_ZERO = prove
 (`!(r:A ring) (W:(A)rh_bose) f e.
        rh_probes_reach r W (ring_0 (rh_bose_signals r W)) f e`,
  REWRITE_TAC[rh_probes_reach]);;

let RH_PROBES_REACH_RENAME_HOM = prove
 (`!(r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) (g:idx->idx).
        rh_bose_embeds r W V g
        ==> ring_homomorphism (rh_bose_signals r W, rh_bose_signals r V)
                              (rh_signal_rename r (rh_bose_l W) g)`,
  ASM_SIMP_TAC[rh_bose_embeds; rh_bose_signals; RH_SIGNAL_RENAME]);;

let RH_PROBES_REACH_RENAME = prove
 (`!(r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) (g:idx->idx) x f e.
        rh_bose r W /\ rh_bose r V /\ rh_bose_embeds r W V g /\
        x IN ring_carrier (rh_bose_signals r W) /\
        rh_probes_reach r W x f e
        ==> rh_probes_reach r V (rh_signal_rename r (rh_bose_l W) g x) f e`,
  ASM_SMT_TAC[rh_probes_reach; RING_HOMOMORPHISM_0;
    RH_PROBES_REACH_RENAME_HOM; RH_BOSE_EMBEDS_READ]);;

let RH_PROBES_REACH_ADD_SAME = prove
 (`!(r:A ring) (W:(A)rh_bose) x y f e.
        rh_bose r W /\
        x IN ring_carrier (rh_bose_signals r W) /\
        y IN ring_carrier (rh_bose_signals r W) /\
        rh_probes_reach r W x f e /\ rh_probes_reach r W y f e
        ==> rh_probes_reach r W (ring_add (rh_bose_signals r W) x y) f e`,
  ASM_SMT_TAC[rh_probes_reach; RING_ADD_LZERO; RING_ADD_RZERO;
    RH_BOSE_READ_RULES; RH_PL_INF_APPLY]);;

let RH_PROBES_REACH_GENUINE = prove
 (`!(r:A ring) (W:(A)rh_bose) (z:idx->A) (v:pl) f e.
        rh_bose r W /\
        (!l. l IN rh_bose_l W ==> z l IN ring_carrier r) /\
        rh_bose_read r W (rh_signal_c r (rh_bose_l W) z) v /\
        &0 <= e /\ (!P. f P <= rh_pl_fun v P + e)
        ==> rh_probes_reach r W (rh_signal_c r (rh_bose_l W) z) f e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_reach] THEN DISJ2_TAC THEN
  EXISTS_TAC `rh_pl_sup v rh_pl_zero` THEN ASM_SMT_TAC[RH_BOSE_READ_RULES;
    RH_PAIR_PL_ZERO; RH_BOSE_TAPS_CENTER; RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY]);;

let rh_probes_tap_reach = new_definition
 `rh_probes_tap_reach (r:A ring) (W:(A)rh_bose) (x:idx->(idx->num)->A)
                      (f:real^2->real) (e:real) <=>
    ?v:pl. rh_bose_tapped r W x v /\
           !P. max (f P) (&0) <= rh_pl_fun v P + e`;;

let RH_PROBES_TAP_REACH_RENAME = prove
 (`!(r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) (g:idx->idx) x f e.
        rh_bose r W /\ rh_bose r V /\ rh_bose_embeds r W V g /\
        rh_probes_tap_reach r W x f e
        ==> rh_probes_tap_reach r V (rh_signal_rename r (rh_bose_l W) g x)
                                f e`,
  ASM_SMT_TAC[rh_probes_tap_reach; RH_BOSE_EMBEDS_TAPPED]);;
