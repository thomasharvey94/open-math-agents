// Enumerate all inclusion-minimal covers, and possibly some redundant covers.
// Usage: cover LIMIT OMITTED_SITE_MASK MODE < incidence.txt. MODE is all or connected.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint32_t;
constexpr int numSites = 27, numLines = 253;
constexpr Mask full = (Mask{1} << numSites) - 1;
std::array<Mask, numLines> sites;
std::array<std::string, numLines> adjacency;
std::array<std::vector<int>, numSites> through;
std::array<bool, numLines> forbidden{};
std::vector<int> chosen, triples;
bool connectedOnly;
std::uint64_t covers = 0, emitted = 0;

bool connected() {
    Mask visited = 1, previous;
    do {
        previous = visited;
        for (unsigned i = 0; i < chosen.size(); ++i) {
            if (!(visited & (Mask{1} << i))) continue;
            for (unsigned j = 0; j < chosen.size(); ++j)
                if (adjacency[chosen[i]][chosen[j]] == '1') visited |= Mask{1} << j;
        }
    } while (previous != visited);
    return std::popcount(visited) == static_cast<int>(chosen.size());
}

void enumerate(Mask uncovered, int remaining) {
    if (!uncovered) {
        ++covers;
        if (connectedOnly && !connected()) return;
        for (int l : chosen) std::cout << l << ' ';
        std::cout << '\n'; ++emitted;
        return;
    }
    int n = std::popcount(uncovered);
    if (n > 3 * remaining) return;
    // At least n-2r future lines must each add three new, hence disjoint, sites.
    int needed = n - 2 * remaining;
    if (needed > 0) {
        Mask eligible = 0;
        int count = 0;
        for (int l : triples) if (!forbidden[l] && (sites[l] & uncovered) == sites[l]) {
            eligible |= sites[l]; ++count;
        }
        if (count < needed || std::popcount(eligible) < 3 * needed) return;
    }
    // Pick the uncovered site with the fewest possibilities. Each candidate
    // must cover at least n-3(r-1) uncovered sites because r-1 lines remain.
    int best = numSites + 1;
    std::array<int, numSites> candidates, options;
    for (Mask active = uncovered; active; active &= active - 1) {
        int p = std::countr_zero(active), count = 0;
        for (int l : through[p]) if (!forbidden[l] && std::popcount(sites[l] & uncovered) >= n - 3*(remaining-1)) {
            options[count++] = l;
            if (count == best) break;
        }
        if (!count) return;
        if (count < best) { best = count; std::copy_n(options.begin(), count, candidates.begin()); }
    }
    for (int i = 0; i < best; ++i) {
        int line = candidates[i];
        chosen.push_back(line);
        enumerate(uncovered & ~sites[line], remaining - 1);
        chosen.pop_back();
        // Later sibling branches exclude this line, so each solution is assigned
        // to the first candidate at this site among its selected supports.
        forbidden[line] = true;
    }
    for (int i = 0; i < best; ++i) forbidden[candidates[i]] = false;
}

int main(int argc, char** argv) {
    assert(argc == 4);
    int limit = std::stoi(argv[1]), n;
    Mask omit = std::stoul(argv[2]);
    std::string mode = argv[3];
    assert(mode == "all" || mode == "connected"); connectedOnly = mode == "connected";
    std::cin >> n; assert(n == numLines);
    for (int l = 0; l < n; ++l) {
        std::cin >> sites[l] >> adjacency[l]; assert(adjacency[l].size() == numLines);
        if (std::popcount(sites[l]) == 3) triples.push_back(l);
        forbidden[l] = (sites[l] & omit) != 0;
        for (int p = 0; p < numSites; ++p) if ((sites[l] >> p) & 1) through[p].push_back(l);
    }
    assert(triples.size() == 49);
    for(auto const & lines : through) assert(lines.size() < numSites);
    enumerate(full & ~omit, limit);
    std::cerr << covers << ' ' << emitted << '\n';
}
