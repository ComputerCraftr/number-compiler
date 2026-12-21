(* Candidate generation only. The row relations, edge inclusion and every
   arithmetic transition are checked by the kernel before publication. *)
structure Guard_Generation =
struct
  fun windows (a :: b :: c :: xs) = [100*a + 10*b + c] :: windows (b :: c :: xs)
    | windows _ = []

  fun ng t inlet =
    let val a = t div 100
        val b = t div 10 mod 10
        val d = t mod 10
        fun digit x carry = (2*x + carry) mod 10
    in 100*digit a inlet + 10*digit b (a div 5) + digit d (b div 5) end

  fun step growing source =
    let
      val buckets = Vector.fromList source
      val n = Vector.length buckets
      fun at i = Vector.sub (buckets, i)
      val birth = if growing then hd (at 0) div 500 else 0
      fun inputs i t =
        if growing then
          if i+1 = n then [0,1]
          else map_filter (fn q => if q div 10 = t mod 100
             then SOME (q mod 10 div 5) else NONE) (at (i+1))
        else if i = 0 then [0]
        else map_filter (fn p => if p mod 100 = t div 10
             then SOME (p div 500) else NONE) (at (i-1))
      fun next i t = map (fn c => if growing then (2*t+c) mod 1000
        else ng t c) (inputs i t)
      fun bucket j = sort_distinct int_ord
        (if j < birth then map (fn t => 100 + (2*t div 10) mod 100) (at 0)
         else maps (next (j-birth)) (at (j-birth)))
    in (map bucket (0 upto (n-1)), birth) end

  fun close growing_first edge =
    let
      fun loop 0 _ = error "No overlap closure"
        | loop rounds entry =
          let
            fun advance i (all as g :: _, bs) =
                  let val (next, b) = step (growing_first = (i mod 2 = 0)) g
                  in (next :: all, b :: bs) end
              | advance _ _ = error "Missing guard phase"
            val (trace, births) = fold advance (0 upto 575) ([entry], [])
            val widened = map2 (fn a => fn b => sort_distinct int_ord (a @ b)) entry (hd trace)
          in if widened = entry then (rev trace, rev births)
             else loop (rounds-1) widened end
    in loop 12 (windows edge) end

  fun from_literal literal =
    let
      val rhs = Thm.concl_of literal |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> snd
      fun unpack b = let val t = snd (HOLogic.dest_number b)
        in [t mod 10, t div 10 mod 10, t div 100] end
      val blocks = HOLogic.dest_list rhs
      val near_digits = take 122 (drop_prefix (fn d => d=0) (maps unpack (take 42 blocks)))
      val far_digits = take 12 (drop_prefix (fn d => d=0) (maps (rev o unpack) (take 5 (rev blocks))))
      val (near, nb) = close false near_digits
      val (far, fb) = close true far_digits
      val births = map2 (fn x => fn y => x+y) nb fb
      fun read g = (case sort_distinct int_ord (map (fn t => t div 100) (nth g 108)) of
          [d] => d | _ => error "Ambiguous cut readout")
    in (near, far, births, map read (take 576 near)) end
end
