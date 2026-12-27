(* ========================================================================= *)
(* General lemmas on scaled measures: for c > 0 a function is integrable for *)
(* measure_scale c m iff it is integrable for m                              *)
(* (WARC_MEASURE_REAL_INTEGRABLE_SCALE for real functions,                   *)
(* WARC_MEASURE_INTEGRABLE_SCALE for functions with values in real^N), and   *)
(* the integral of a function with values in real^N for measure_scale c m is *)
(* c times its integral for m (WARC_MEASURE_INTEGRAL_SCALE).                 *)
(*                                                                           *)
(* Loading: the three needs lines below in this order. The file sets its     *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 46 theorems of this file are kept.   *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilarch_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/archseedc1.ml";;
type_invention_error := weilarch_saved_tie;;

let weilarch_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: scaled measures (the one for real functions is            *)
(* MEASURE_SCALE_REAL_INTEGRABLE of FLT/measureintegral.ml).                 *)
(* ------------------------------------------------------------------------- *)

let WARC_MEASURE_REAL_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (c:real) (g:A->real).
       &0 < c
       ==> (measure_real_integrable (measure_scale c m) g <=>
            measure_real_integrable m g)`,
  MATCH_ACCEPT_TAC MEASURE_SCALE_REAL_INTEGRABLE);;

let WARC_MEASURE_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (f:A->real^N) (c:real).
     &0 < c
     ==> (measure_integrable (measure_scale c m) f <=>
          measure_integrable m f)`,
  SIMP_TAC[measure_integrable; WARC_MEASURE_REAL_INTEGRABLE_SCALE]);;

let WARC_MEASURE_INTEGRAL_SCALE = prove
 (`!(m:A measure_space) (f:A->real^N) (c:real).
     &0 < c
     ==> measure_integral (measure_scale c m) f = c % measure_integral m f`,
  MATCH_ACCEPT_TAC
   TATEFOURIER_COMPLEXTESTFUN_ZERO_SELF_SC_MEASURE_INTEGRAL_SCALE);;

the_interface := weilarch_saved_interface;;
