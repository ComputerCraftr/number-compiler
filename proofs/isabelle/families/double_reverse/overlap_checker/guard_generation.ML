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

  (* Find an inductive entry cover without retaining intermediate frames. *)
  fun close_period period growing_first edge =
    let
      fun advance 0 _ g = g
        | advance n grow g = advance (n-1) (not grow) (fst (step grow g))
      fun loop 0 _ = error "No overlap closure"
        | loop rounds entry =
            let val final = advance period growing_first entry
                val widened = map2 (fn a => fn b => sort_distinct int_ord (a @ b)) entry final
            in if widened = entry then entry else loop (rounds-1) widened end
    in loop 12 (windows edge) end

  fun from_literal_config period growing_first odd near_width far_width literal =
    let
      val rhs = Thm.concl_of literal |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> snd
      fun unpack b = let val t = snd (HOLogic.dest_number b)
        in [t mod 10, t div 10 mod 10, t div 100] end
      val near_unpack = if odd then rev o unpack else unpack
      val blocks = (if growing_first then rev else I) (HOLogic.dest_list rhs)
      val near_digits = take near_width (drop_prefix (fn d => d=0) (maps near_unpack (take (near_width div 3 + 2) blocks)))
      val far_digits = take far_width (drop_prefix (fn d => d=0) (maps (rev o near_unpack) (take (far_width div 3 + 2) (rev blocks))))
    in (close_period period growing_first near_digits,
        close_period period (not growing_first) far_digits) end
end
