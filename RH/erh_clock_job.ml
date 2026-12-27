(* ========================================================================= *)
(* The inputs to one clock job (one packet, lane and bit) for a general      *)
(* number field K: a pitch, an anchor y, an idempotent bit and one pad per   *)
(* chunk; the low signals gamma bit + pad, the integer signal of each        *)
(* letter, the holdings supplied in the input, the input log widths, the     *)
(* output width target and the pull back of the inputs along a map of        *)
(* labels. General version of RH/rh_clock_job.ml (K = Q).                    *)
(*                                                                           *)
(*   (A)erh_clock_job, erh_clock_job_mk  the data of a job                   *)
(*   erh_clock_job kh p gm E jb          the typing of a job                 *)
(*   erh_clock_job_low kh gm jb i        the low signal gm bit + pad i       *)
(*   erh_clock_job_letter kh gm jb l     the signal of the letter l          *)
(*   erh_clock_job_held p kh gm jb V     the holdings supplied in the input  *)
(*   erh_clock_job_small p kh gm jb E eta_r  the input log widths            *)
(*   rh_clock_job_width_goal p eta_r     the output width target (does not   *)
(*                                       depend on K: RH/rh_clock_job.ml)    *)
(*   erh_clock_job_comap f jb            the pull back along a map of labels *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The field K is a ring kh:A ring (conventions of                        *)
(*    Tensor/tr_arith_place_defs.ml); its ring of integers O_K is            *)
(*    ring_of_integers kh, whose operations are those of kh                  *)
(*    (RING_OF_INTEGERS), so sums and products in O_K are ring_add kh and    *)
(*    ring_mul kh. No statement of this file needs a field or number field   *)
(*    hypothesis on kh.                                                      *)
(*  - Labels: as for views (Tensor/rh_price_view_defs.ml), the labels are a  *)
(*    set of idx (a label set E:idx->bool, or the carrier of a view); a      *)
(*    signal on E with values in O_K is a function idx->A used on E, with    *)
(*    values in ring_carrier(ring_of_integers kh) there.                     *)
(*  - The data of a job (the pitch, then y, bit, pad) form the polymorphic   *)
(*    record type (A)erh_clock_job built by erh_clock_job_mk j y bit pad     *)
(*    with j:rh_clock_pitch (RH/rh_clock_pitch.ml, which does not depend on  *)
(*    K) and the accessors erh_clock_job_pitch, _y, _bit, _pad (pad i for    *)
(*    chunks i < B).                                                         *)
(*  - The multiplier gamma in O_K is gm:A (gamma is a HOL constant). The     *)
(*    predicate erh_clock_job kh p gm E jb is the typing of a job:           *)
(*    rh_clock_pitch p of the pitch, gm in O_K, the signals y, bit and pad i *)
(*    (i < B) in O_K on E, and bit idempotent (ring_mul kh) on E.            *)
(*  - The low signals and the signals of the letters are                     *)
(*    erh_clock_job_low kh gm jb i and erh_clock_job_letter kh gm jb on the  *)
(*    letter type rh_clock_letter (RH/rh_clock_window_api.ml; the alphabet   *)
(*    is rh_clock_letters (rh_clock_params_big_b p)).                        *)
(*  - The holdings are erh_clock_job_held p kh gm jb V for a view            *)
(*    V:(real^2)view (holdings of RH/rh_label_holds.ml, polymorphic in the   *)
(*    signal type, at the center of V; letters of the alphabet).             *)
(*  - The input widths are erh_clock_job_small p kh gm jb E eta_r (labels in *)
(*    E); the width bound on O_K is erh_width_le (ring_of_integers kh) of    *)
(*    RH/erh_primes_digit_defs.ml, which includes the typing of the element  *)
(*    (in the carrier).                                                      *)
(*  - The output width target does not mention K: it is                      *)
(*    rh_clock_job_width_goal of RH/rh_clock_job.ml.                         *)
(*  - The pull back along f (a map of labels from E' to E) is                *)
(*    erh_clock_job_comap f jb (same pitch, signals composed with f);        *)
(*    ERH_CLOCK_JOB_COMAP is its typing. ERH_CLOCK_JOB_HELD_COMAP asks       *)
(*    rh_view_le (rh_view_comap (rh_view_carrier V') (rh_view_center V) f)   *)
(*    (rh_view_center V'), with the carrier of V' as in                      *)
(*    RH_VIEW_HOLDS_ON_PULL.                                                 *)
(*  - ERH_CLOCK_JOB_LETTER_IN: the letters are integral on E.                *)
(*                                                                           *)
(* Priority: prioritize_real (widths); ring elements are typed.              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_clock_pitch.ml";;
needs "RH/rh_clock_window_api.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/rh_clock_job.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Jobs.                                                                     *)
(* ------------------------------------------------------------------------- *)

let erh_clock_job_INDUCT,erh_clock_job_RECURSION = define_type
 "erh_clock_job = erh_clock_job_mk rh_clock_pitch (idx->A) (idx->A)
                                   (num->idx->A)";;

let erh_clock_job_pitch = new_recursive_definition erh_clock_job_RECURSION
 `erh_clock_job_pitch (erh_clock_job_mk j (y:idx->A) bit pad) = j`;;

let erh_clock_job_y = new_recursive_definition erh_clock_job_RECURSION
 `erh_clock_job_y (erh_clock_job_mk j (y:idx->A) bit pad) = y`;;

let erh_clock_job_bit = new_recursive_definition erh_clock_job_RECURSION
 `erh_clock_job_bit (erh_clock_job_mk j (y:idx->A) bit pad) = bit`;;

let erh_clock_job_pad = new_recursive_definition erh_clock_job_RECURSION
 `erh_clock_job_pad (erh_clock_job_mk j (y:idx->A) bit pad) = pad`;;

let erh_clock_job = new_definition
 `erh_clock_job (kh:A ring) (p:rh_clock_params) (gm:A) (E:idx->bool)
                (jb:(A)erh_clock_job) <=>
    rh_clock_pitch p (erh_clock_job_pitch jb) /\
    gm IN ring_carrier(ring_of_integers kh) /\
    (!e. e IN E
         ==> erh_clock_job_y jb e IN ring_carrier(ring_of_integers kh)) /\
    (!e. e IN E
         ==> erh_clock_job_bit jb e IN ring_carrier(ring_of_integers kh)) /\
    (!i e. i < rh_clock_params_big_b p /\ e IN E
           ==> erh_clock_job_pad jb i e IN ring_carrier(ring_of_integers kh)) /\
    (!e. e IN E
         ==> ring_mul kh (erh_clock_job_bit jb e) (erh_clock_job_bit jb e) =
             erh_clock_job_bit jb e)`;;

(* ------------------------------------------------------------------------- *)
(* Low signals and letters.                                                  *)
(* ------------------------------------------------------------------------- *)

let erh_clock_job_low = new_definition
 `erh_clock_job_low (kh:A ring) (gm:A) (jb:(A)erh_clock_job) (i:num) =
    \e:idx. ring_add kh (ring_mul kh gm (erh_clock_job_bit jb e))
                        (erh_clock_job_pad jb i e)`;;

let erh_clock_job_letter = define
 `(erh_clock_job_letter (kh:A ring) (gm:A) (jb:(A)erh_clock_job)
                        rh_clock_letter_bit =
     erh_clock_job_bit jb) /\
  (erh_clock_job_letter kh gm jb (rh_clock_letter_low i) =
     erh_clock_job_low kh gm jb i) /\
  (erh_clock_job_letter kh gm jb (rh_clock_letter_pad i) =
     erh_clock_job_pad jb i)`;;

(* ------------------------------------------------------------------------- *)
(* Holdings and input widths (the output width target is                     *)
(* rh_clock_job_width_goal of RH/rh_clock_job.ml).                           *)
(* ------------------------------------------------------------------------- *)

let erh_clock_job_held = new_definition
 `erh_clock_job_held (p:rh_clock_params) (kh:A ring) (gm:A)
                     (jb:(A)erh_clock_job) (V:(real^2)view) <=>
    rh_view_holds_on (rh_view_center V)
      (rh_clock_pitch_uy (erh_clock_job_pitch jb)) (erh_clock_job_y jb) /\
    (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
         ==> rh_view_holds_on (rh_view_center V)
               (rh_clock_pitch_ux (erh_clock_job_pitch jb))
               (erh_clock_job_letter kh gm jb l))`;;

let erh_clock_job_small = new_definition
 `erh_clock_job_small (p:rh_clock_params) (kh:A ring) (gm:A)
                      (jb:(A)erh_clock_job) (E:idx->bool) (eta_r:real) <=>
    (!e. e IN E
         ==> erh_width_le (ring_of_integers kh) (erh_clock_job_y jb e)
               (&(rh_clock_params_big_b p))) /\
    (!l e. l IN rh_clock_letters (rh_clock_params_big_b p) /\ e IN E
           ==> erh_width_le (ring_of_integers kh)
                 (erh_clock_job_letter kh gm jb l e)
                 (&(rh_clock_params_big_b p) pow 3 +
                  &(rh_clock_letter_cost l) * eta_r))`;;

(* ------------------------------------------------------------------------- *)
(* Pull back along a map of labels.                                          *)
(* ------------------------------------------------------------------------- *)

let erh_clock_job_comap = new_definition
 `erh_clock_job_comap (f:idx->idx) (jb:(A)erh_clock_job) =
    erh_clock_job_mk (erh_clock_job_pitch jb)
      (\e. erh_clock_job_y jb (f e)) (\e. erh_clock_job_bit jb (f e))
      (\i e. erh_clock_job_pad jb i (f e))`;;

let ERH_CLOCK_JOB_COMAP = prove
 (`!(kh:A ring) p gm E E' f jb.
        erh_clock_job kh p gm E jb /\ (!e. e IN E' ==> f e IN E)
        ==> erh_clock_job kh p gm E' (erh_clock_job_comap f jb)`,
  ASM_SMT_TAC[erh_clock_job; erh_clock_job_comap; erh_clock_job_pitch;
    erh_clock_job_y; erh_clock_job_bit; erh_clock_job_pad]);;

let ERH_CLOCK_JOB_COMAP_LETTER = prove
 (`!(kh:A ring) gm f (jb:(A)erh_clock_job) l.
        erh_clock_job_letter kh gm (erh_clock_job_comap f jb) l =
        \e. erh_clock_job_letter kh gm jb l (f e)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:rh_clock_letter`,`l:rh_clock_letter`) THEN
  MATCH_MP_TAC rh_clock_letter_INDUCT THEN
  REWRITE_TAC[erh_clock_job_letter; erh_clock_job_low; erh_clock_job_comap;
              erh_clock_job_bit; erh_clock_job_pad]);;

let ERH_CLOCK_JOB_HELD_COMAP = prove
 (`!p (kh:A ring) gm jb V V' f.
        erh_clock_job_held p kh gm jb V /\
        rh_view_le (rh_view_comap (rh_view_carrier V') (rh_view_center V) f)
                   (rh_view_center V')
        ==> erh_clock_job_held p kh gm (erh_clock_job_comap f jb) V'`,
  ASM_SMT_TAC[erh_clock_job_held; ERH_CLOCK_JOB_COMAP_LETTER; erh_clock_job_comap;
    erh_clock_job_y; erh_clock_job_pitch; RH_VIEW_HOLDS_ON_PULL;
    RH_VIEW_REL_CENTER]);;

(* ------------------------------------------------------------------------- *)
(* Typing of the letters.                                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_JOB_LETTER_IN = prove
 (`!(kh:A ring) p gm E jb l e.
        erh_clock_job kh p gm E jb /\
        l IN rh_clock_letters (rh_clock_params_big_b p) /\ e IN E
        ==> erh_clock_job_letter kh gm jb l e IN
            ring_carrier(ring_of_integers kh)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_clock_job; rh_clock_letters; IN_INSERT; IN_UNION;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[erh_clock_job_letter; erh_clock_job_low] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_ADD; RING_MUL]);;
