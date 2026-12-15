# Independent pure-stdlib Julia verification of all 52 strips and 1,326 pairwise separations.
include("decimal.jl")

function frac(t)
    a = split(t, '/')
    @assert 1 <= length(a) <= 2
    parse(BigInt, a[1]) // (length(a) == 1 ? big(1) : parse(BigInt, a[2]))
end

function check_limits()
    w = Dict(first(r) => last(r) for r in split.(readlines("data/witness_h5.tsv")) if !isempty(r))
    δ, η, ε, d = decimal(w["delta"]), decimal(w["eta"]), decimal(w["epsilon"]), decimal(w["d"])
    rem = decimal.(readlines("data/remote_h5.txt"))
    @assert length(rem) == 23
    h = rem[23]
    ten(n) = (big(10) // 1)^n
    @assert η == 0 && 0 < ε && 0 < δ && d > 4 * ten(-2)
    @assert 16 * ten(-2) < h < 17 * ten(-2)
    @assert sum(abs, rem[1:6]) < 1 // 2
    @assert sum(abs, rem[7:13]) < 1 // 10
    @assert sum(abs, rem[14:17]) < 4
    @assert sum(abs, rem[18:22]) < 2

    # Scale-1 collar & quintic perturbation budgets
    @assert 500 * 5 * 202 < ten(6)
    @assert 2 * (12 * 29 * 100 + 360 + 4) * ten(12) < ten(17)
    @assert 2 * (12 * 29 * 101^2 + 36 * 101 + 4) * ten(8) < ten(17)
    @assert 44 * ten(-20) * ten(17) < 1
    @assert (1 // 2) * big(404)^5 < ten(13) && (1 // 10) * big(404)^6 < ten(15)
    @assert 4 * big(404)^3 < 3 * ten(8) && 2 * big(404)^4 < 6 * ten(10)
    lam_inv = ten(18)
    @assert (δ * lam_inv / ε) * ten(12) + (δ^2 * lam_inv^2 / ε) * ten(14) + (δ * lam_inv) * ten(11) < ten(-80)
    @assert (δ * lam_inv) * ten(10) + (δ^2 * lam_inv^2) * ten(12) < ten(-80)

    # Scale-2 spatial separation & transfer budgets
    @assert 3 * 101 * ten(18) * δ < ten(-219) < 32 // 100
    @assert (32 // 100)^2 < (4 // 5)^2 * h * (99 // 100)
    @assert h * (601 // 100) * (5 // 4)^2 < (13 // 10)^2
    tau = 13 * ten(-220)
    @assert (ten(5) * δ + ten(4) * δ^2) / ε + ten(4) * δ + (4000 / ε + 20) * tau < ten(-80)
    @assert ten(3) * δ + 100 * tau < ten(-80)
    @assert h^2 * (99 // 100)^2 > 25 // 1000

    # Return-map displacement & log-multiplier transfer
    @assert 2 * ten(16) < ten(17) && 2 * ten(16) * (ten(8) + ten(19)) < ten(36)
    travel = 4 * ten(16) * ε
    @assert travel < ten(-24) && 2 * ε * ten(18) < 1
    disp = 2 * ten(-74) + travel * ten(23)
    err = 2 * ten(-66) + travel * ten(42) + 2 * ε * ten(41)
    @assert disp < ten(-73) && err < ten(-60)
    @assert ε * (ten(-46) - err) > ten(-171)
    @assert ε * (ten(-39) - err) / 2000 > ten(-163)
    return h
end

function report()
    h = check_limits()
    labels = split.(readlines(only(ARGS)))
    rows = split.(readlines("data/strips_h5.tsv")[2:end])
    centers = split.(readlines("data/centers.tsv"))
    roots = parse.(Int, readlines("data/roots_h5.txt"))
    @assert length(rows) == 52 && length(labels) == length(centers) == 30 && length(roots) == 22
    @assert count(r -> r[5] == "repelling", rows) == 26
    @assert count(r -> r[5] == "attracting", rows) == 26
    for (i, (idx, f, a, b, s)) in enumerate(rows)
        @assert parse(Int, idx) == i && frac(a) < frac(b)
        if i <= 30
            _, n, e, r = centers[i]
            @assert f == n && labels[i][1:3] == [idx, f, s]
            m = f == "Far" ? big(10)^72 : big(1)
            @assert frac(a) + frac(b) == 2 * m * decimal(e)
            @assert frac(b) - frac(a) == 4 * m * decimal(r)
        else
            j = i - 30
            rn = roots[j]
            @assert f == "Remote" && s == (isodd(j) ? "attracting" : "repelling")
            @assert frac(a) == -(h * (rn + 2) // 100)^2 && frac(b) == -(h * (rn - 2) // 100)^2
        end
    end
    println("i\tj\treason")
    n_energy = 0
    n_spatial = 0
    for i in 1:51, j in (i + 1):52
        if i <= 30 < j
            label = "spatial"
            n_spatial += 1
        else
            @assert frac(rows[i][4]) < frac(rows[j][3]) || frac(rows[j][4]) < frac(rows[i][3])
            label = "energy"
            n_energy += 1
        end
        println(i, "\t", j, "\t", label)
    end
    @assert n_energy == 666 && n_spatial == 660
    flush(stdout)
end

report()
