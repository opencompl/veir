// REQUIRES: rv64-exec, llc
// RUN: ./Tools/vcc -O --parallel %S/main.c %S/mcu-max.c -o %t.exe
// RUN: %rv64-run %t.exe < %S/input.txt | grep '^bestmove' | diff %S/expected.txt -
// RUN: ./Tools/vcc -O --llvm-O2 --parallel %S/main.c %S/mcu-max.c -o %t.llvm-O2.exe
// RUN: %rv64-run %t.llvm-O2.exe < %S/input.txt | grep '^bestmove' | diff %S/expected.txt -

// mcu-max, a small chess engine (https://github.com/Gissio/mcu-max), MIT
// licensed: see LICENSE. This file is its UCI front end,
// examples/mcu-max-uci/main.c; mcu-max.c and mcu-max.h are from src/. The
// sources are unchanged apart from this header and one change to mcu-max.c:
// its hash keys come from a fixed-seed xorshift32 instead of rand(), so the
// moves it chooses don't depend on the C library.
//
// This is the first game of mcu-max's smoke test (tests/smoke): the engine
// replays its side of the first of 5 saved games against Stockfish
// (games.pgn) and must choose exactly the same 11 moves (expected.txt). The
// smoke test's input.txt and expected.txt are cut after that game: the whole
// test took about 20 seconds under QEMU, and as each game starts with
// ucinewgame, which resets the engine, the cut changes none of the moves. The
// new hash keys leave those moves unchanged, as do other seeds: a natively
// compiled build still matches expected.txt.

/*
 * mcu-max UCI chess interface example
 *
 * (C) 2022-2024 Gissio
 *
 * License: MIT
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mcu-max.h"

#define MAIN_VALID_MOVES_NUM 512

void print_board(void)
{
    const char *symbols = ".PNBRQK?.pnbrqk?";

    printf("  +-----------------+\n");

    for (uint32_t y = 0; y < 8; y++)
    {
        printf("%d | ", (int)(8 - y));
        for (uint32_t x = 0; x < 8; x++)
            printf("%c ", symbols[mcumax_get_piece(MCUMAX_SQUARE(x, 7 - y))]);
        printf("|\n");
    }

    printf("  +-----------------+\n");
    printf("    a b c d e f g h\n");

    printf("\n");
}

mcumax_square get_square(char *s)
{
    uint8_t file = s[0] - 'a';
    uint8_t rank = s[1] - '1';
    if ((file > 7) || (rank > 7))
        return MCUMAX_SQUARE_INVALID;

    return MCUMAX_SQUARE(file, rank);
}

bool is_square_valid(char *s)
{
    return (get_square(s) != MCUMAX_SQUARE_INVALID);
}

bool is_move_valid(char *s)
{
    return is_square_valid(s) && is_square_valid(s + 2);
}

void print_square(mcumax_square square)
{
    printf("%c%c",
           'a' + MCUMAX_SQUARE_FILE(square),
           '1' + MCUMAX_SQUARE_RANK(square));
}

void print_move(mcumax_move move)
{
    if ((move.from == MCUMAX_SQUARE_INVALID) ||
        (move.to == MCUMAX_SQUARE_INVALID))
        printf("0000");
    else
    {
        print_square(move.from);
        print_square(move.to);

        // Promotion (always to queen)
        if ((MCUMAX_PIECE_TYPE(mcumax_get_piece(move.from)) == MCUMAX_PAWN) &&
            ((MCUMAX_SQUARE_RANK(move.to) == 0) ||
             (MCUMAX_SQUARE_RANK(move.to) == 7)))
            printf("q");
    }
}

bool send_uci_command(char *line)
{
    char *token = strtok(line, " \n");

    if (!token)
        return false;

    if (!strcmp(token, "uci"))
    {
        printf("id name " MCUMAX_ID "\n");
        printf("id author " MCUMAX_AUTHOR "\n");
        printf("uciok\n");
    }
    else if (!strcmp(token, "ucinewgame"))
        mcumax_init();
    else if (!strcmp(token, "isready"))
        printf("readyok\n");
    else if (!strcmp(token, "d"))
    {
        static const char *const states[] = {
            "", "Check", "Stalemate", "Checkmate"};

        char fen_string[MCUMAX_FEN_SIZE];
        mcumax_get_fen_position(fen_string);

        print_board();
        printf("Fen: %s\n", fen_string);
        printf("%s\n", states[mcumax_get_game_state()]);
    }
    else if (!strcmp(token, "l"))
    {
        mcumax_move valid_moves[MAIN_VALID_MOVES_NUM];
        uint32_t valid_moves_num = mcumax_search_valid_moves(valid_moves, MAIN_VALID_MOVES_NUM);

        if (valid_moves_num > MAIN_VALID_MOVES_NUM)
            valid_moves_num = MAIN_VALID_MOVES_NUM;

        for (uint32_t i = 0; i < valid_moves_num; i++)
        {
            print_move(valid_moves[i]);
            printf(" ");
        }
        printf("\n");
    }
    else if (!strcmp(token, "position"))
    {
        int fen_index = 0;
        char fen_string[256];

        while ((token = strtok(NULL, " \n")))
        {
            if (fen_index && !strcmp(token, "moves"))
            {
                // FEN with omitted trailing fields
                mcumax_set_fen_position(fen_string);

                fen_index = 0;
            }
            else if (fen_index)
            {
                if (strlen(fen_string) + strlen(token) + 2 <= sizeof(fen_string))
                {
                    strcat(fen_string, token);
                    strcat(fen_string, " ");
                }

                fen_index++;
                if (fen_index > 6)
                {
                    mcumax_set_fen_position(fen_string);

                    fen_index = 0;
                }
            }
            else
            {
                if (!strcmp(token, "startpos"))
                    mcumax_init();
                else if (!strcmp(token, "fen"))
                {
                    fen_index = 1;
                    strcpy(fen_string, "");
                }
                else if (is_move_valid(token))
                {
                    mcumax_play_move((mcumax_move){
                        get_square(token + 0),
                        get_square(token + 2),
                    });
                }
            }
        }

        // FEN at end of line with omitted trailing fields
        if (fen_index)
            mcumax_set_fen_position(fen_string);
    }
    else if (!strcmp(token, "go"))
    {
        // Search limits are fixed when compiling mcu-max
        // (MCUMAX_SEARCH_NODE_MAX, MCUMAX_SEARCH_DEPTH_MAX): go parameters
        // such as nodes, depth, movetime and wtime/btime are ignored
        mcumax_move move = mcumax_search_best_move();

        printf("bestmove ");
        print_move(move);
        printf("\n");
    }
    else if (!strcmp(token, "quit"))
        return true;
    else
        printf("Unknown command: %s\n", token);

    return false;
}

int main(void)
{
    mcumax_init();

    while (true)
    {
        fflush(stdout);

        static char line[65536];
        if (!fgets(line, sizeof(line), stdin))
            break;

        if (send_uci_command(line))
            break;
    }
}
