# Exact rational Bernstein interpolation along the separating rectangle and 1,326-pair report.
using LinearAlgebra
include("decimal.jl")

function boundary()
    p, k, g, d, u, v, b = decimal.(readlines("data/params.txt")[1:7])
    H(x, y) = x^2 - b * y^2 + u * x^3 + v * x^2 * y + y^3 -
              ((y - p * x) * (y - k * x) - d * x^2)^2 - (g * x * (y - p * x))^2
    nodes = [big(i) // 4 for i in 0:4]
    basis = [binomial(4, j) * t^j * (1 - t)^(4 - j) for t in nodes, j in 0:4]
    # Endpoints in hundredths. Split the base at the origin.
    for (x, y, X, Y) in [(-4, 0, -4, 12), (4, 0, 4, 12), (-4, 12, 4, 12), (-4, 0, 0, 0), (0, 0, 4, 0)]
        values = [H((x + (X - x) * t) / 100, (y + (Y - y) * t) / 100) for t in nodes]
        coeff = basis \ values
        @assert basis * coeff == values && all(>=(0), coeff)
    end
    @assert 0 < 5 < 7 < 12 < 85 < 150
end

repeat_families(names) = [f for (f, n) in zip(names, [11, 13, 6, 3, 2]) for _ in 1:n]

function report()
    boundary()
    levels = split.(readlines("data/levels.tsv"))
    @assert length(levels) == 35
    families = ["Pocket", "Outer", "Merged", "Cap", "Far"]
    @assert first.(levels) == repeat_families(families)
    bands = [(f, decimal(h), decimal(k)) for ((f, h, _), (g, k, _)) in
             zip(levels, levels[2:end]) if f == g]
    @assert length(bands) == 30 && all(a -> a[2] < a[3], bands)
    roots = parse.(Int, readlines("data/roots_h5.txt"))
    @assert length(roots) == 22
    h = decimal(last(readlines("data/remote_h5.txt")))
    @assert h > 0
    append!(bands, [("Remote", h * (rn - 1) // 100, h * (rn + 1) // 100) for rn in roots])
    @assert length(bands) == 52
    tally = zeros(Int, 5)
    for i in 1:51, j in (i + 1):52
        f, l, r = bands[i]
        g, s, t = bands[j]
        if (f == "Remote") != (g == "Remote")
            code = 4
        elseif f == "Remote" && g == "Remote"
            @assert r < s || t < l
            code = 5
        elseif r < s || t < l
            code = 1
        elseif r == s || t == l
            code = 2
        else
            @assert f == "Pocket" && g == "Outer" && r < 0 && t < 0
            code = 3
        end
        tally[code] += 1
        println(i, ",", j, ",", ("gap", "touch", "rectangle", "scale", "remote")[code])
    end
    @assert tally == [381, 44, 10, 660, 231]
    flush(stdout)
end

report()
