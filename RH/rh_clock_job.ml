(* ========================================================================= *)
(* The inputs to one clock job (one packet, lane and bit) for K = Q: a       *)
(* pitch, an anchor y, an idempotent bit and one pad per chunk; the low      *)
(* signals gamma bit + pad, the integer signal of each letter, the holdings  *)
(* supplied in the input, the input log widths, the output width target and  *)
(* the pull back of the inputs along a map of labels.                        *)
(*                                                                           *)
(* Encoding (K = Q, so the ring of integers is Z and signals are integer     *)
(* valued).                                                                  *)
(*  - Labels: as for views (Tensor/rh_price_view_defs.ml), the labels are a  *)
(*    set of idx (a label set E:idx->bool, or the carrier of a view on E); a *)
(*    signal on E is a function idx->int used on E.                          *)
(*  - The data of a job (the pitch, then y, bit, pad) form the record type   *)
(*    rh_clock_job built by rh_clock_job_mk j y bit pad with                 *)
(*    j:rh_clock_pitch (RH/rh_clock_pitch.ml) and the accessors              *)
(*    rh_clock_job_pitch, _y, _bit, _pad (pad i for chunks i < B). The       *)
(*    predicate rh_clock_job p E jb is the typing of a job: rh_clock_pitch p *)
(*    of the pitch, and bit idempotent on E.                                 *)
(*  - The multiplier gamma is an integer gm given to the functions that use  *)
(*    it (gamma is a HOL constant): the low signals and the signals of the   *)
(*    letters are rh_clock_job_low gm jb i and rh_clock_job_letter gm jb, on *)
(*    the letter type rh_clock_letter (RH/rh_clock_window_api.ml; the        *)
(*    alphabet is rh_clock_letters (rh_clock_params_big_b p)).               *)
(*  - The holdings are rh_clock_job_held p gm jb V for a view V:(real^2)view *)
(*    (holdings of RH/rh_label_holds.ml at the center of V, letters of the   *)
(*    alphabet); the input widths are rh_clock_job_small p gm jb E eta_r     *)
(*    (labels in E); the width bound is rh_width_le                          *)
(*    (RH/rh_primes_digit_defs.ml). The output width target is               *)
(*    rh_clock_job_width_goal p eta_r.                                       *)
(*  - The pull back along f (a map of labels from E' to E) is                *)
(*    rh_clock_job_comap f jb (same pitch, signals composed with f);         *)
(*    RH_CLOCK_JOB_COMAP is its typing. RH_CLOCK_JOB_HELD_COMAP asks         *)
(*    rh_view_le (rh_view_comap (rh_view_carrier V') (rh_view_center V) f)   *)
(*    (rh_view_center V'), with the carrier of V' as in                      *)
(*    RH_VIEW_HOLDS_ON_PULL.                                                 *)
(*                                                                           *)
(* Priority: prioritize_real (widths); integer signals are typed.            *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_pitch.ml";;
needs "RH/rh_clock_window_api.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_primes_digit_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Jobs.                                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_clock_job_INDUCT,rh_clock_job_RECURSION = define_type
 "rh_clock_job = rh_clock_job_mk rh_clock_pitch (idx->int) (idx->int)
                                 (num->idx->int)";;

let rh_clock_job_pitch = define
 `rh_clock_job_pitch (rh_clock_job_mk j y bit pad) = j`;;

let rh_clock_job_y = define
 `rh_clock_job_y (rh_clock_job_mk j y bit pad) = y`;;

let rh_clock_job_bit = define
 `rh_clock_job_bit (rh_clock_job_mk j y bit pad) = bit`;;

let rh_clock_job_pad = define
 `rh_clock_job_pad (rh_clock_job_mk j y bit pad) = pad`;;

let rh_clock_job = new_definition
 `rh_clock_job (p:rh_clock_params) (E:idx->bool) (jb:rh_clock_job) <=>
    rh_clock_pitch p (rh_clock_job_pitch jb) /\
    (!e. e IN E
         ==> rh_clock_job_bit jb e * rh_clock_job_bit jb e =
             rh_clock_job_bit jb e)`;;

(* ------------------------------------------------------------------------- *)
(* Low signals and letters.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_clock_job_low = new_definition
 `rh_clock_job_low (gm:int) (jb:rh_clock_job) (i:num) =
    \e:idx. gm * rh_clock_job_bit jb e + rh_clock_job_pad jb i e`;;

let rh_clock_job_letter = define
 `(rh_clock_job_letter (gm:int) (jb:rh_clock_job) rh_clock_letter_bit =
     rh_clock_job_bit jb) /\
  (rh_clock_job_letter gm jb (rh_clock_letter_low i) =
     rh_clock_job_low gm jb i) /\
  (rh_clock_job_letter gm jb (rh_clock_letter_pad i) =
     rh_clock_job_pad jb i)`;;

(* ------------------------------------------------------------------------- *)
(* Holdings, input widths and the output width target.                       *)
(* ------------------------------------------------------------------------- *)

let rh_clock_job_held = new_definition
 `rh_clock_job_held (p:rh_clock_params) (gm:int) (jb:rh_clock_job)
                    (V:(real^2)view) <=>
    rh_view_holds_on (rh_view_center V)
      (rh_clock_pitch_uy (rh_clock_job_pitch jb)) (rh_clock_job_y jb) /\
    (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
         ==> rh_view_holds_on (rh_view_center V)
               (rh_clock_pitch_ux (rh_clock_job_pitch jb))
               (rh_clock_job_letter gm jb l))`;;

let rh_clock_job_small = new_definition
 `rh_clock_job_small (p:rh_clock_params) (gm:int) (jb:rh_clock_job)
                     (E:idx->bool) (eta_r:real) <=>
    (!e. e IN E
         ==> rh_width_le (rh_clock_job_y jb e) (&(rh_clock_params_big_b p))) /\
    (!l e. l IN rh_clock_letters (rh_clock_params_big_b p) /\ e IN E
           ==> rh_width_le (rh_clock_job_letter gm jb l e)
                 (&(rh_clock_params_big_b p) pow 3 +
                  &(rh_clock_letter_cost l) * eta_r))`;;

let rh_clock_job_width_goal = new_definition
 `rh_clock_job_width_goal (p:rh_clock_params) (eta_r:real) =
    (&(rh_clock_params_d p) - &(rh_clock_params_m p)) * eta_r +
    &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 200`;;

(* ------------------------------------------------------------------------- *)
(* Pull back along a map of labels.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_clock_job_comap = new_definition
 `rh_clock_job_comap (f:idx->idx) (jb:rh_clock_job) =
    rh_clock_job_mk (rh_clock_job_pitch jb)
      (\e. rh_clock_job_y jb (f e)) (\e. rh_clock_job_bit jb (f e))
      (\i e. rh_clock_job_pad jb i (f e))`;;

let RH_CLOCK_JOB_COMAP = prove
 (`!p E E' f jb.
        rh_clock_job p E jb /\ (!e. e IN E' ==> f e IN E)
        ==> rh_clock_job p E' (rh_clock_job_comap f jb)`,
  ASM_SMT_TAC[rh_clock_job; rh_clock_job_comap; rh_clock_job_pitch;
    rh_clock_job_bit]);;

let RH_CLOCK_JOB_COMAP_LETTER = prove
 (`!gm f jb l.
        rh_clock_job_letter gm (rh_clock_job_comap f jb) l =
        \e. rh_clock_job_letter gm jb l (f e)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:rh_clock_letter`,`l:rh_clock_letter`) THEN
  MATCH_MP_TAC rh_clock_letter_INDUCT THEN
  REWRITE_TAC[rh_clock_job_letter; rh_clock_job_low; rh_clock_job_comap;
              rh_clock_job_bit; rh_clock_job_pad]);;

let RH_CLOCK_JOB_HELD_COMAP = prove
 (`!p gm jb V V' f.
        rh_clock_job_held p gm jb V /\
        rh_view_le (rh_view_comap (rh_view_carrier V') (rh_view_center V) f)
                   (rh_view_center V')
        ==> rh_clock_job_held p gm (rh_clock_job_comap f jb) V'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_job_held; RH_CLOCK_JOB_COMAP_LETTER; rh_clock_job_comap;
    rh_clock_job_y; rh_clock_job_pitch] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_PULL; RH_VIEW_REL_CENTER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL THEN
    EXISTS_TAC `rh_view_center (V:(real^2)view)` THEN
    ASM_SIMP_TAC[RH_VIEW_REL_CENTER]]);;
