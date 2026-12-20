/*
 * ============================================================
 *  项目名称：数制工坊 —— 基于 C 语言的进制转换器
 *  课程任务：C 语言课程设计（任务 4：进制转换器，可视化菜单）
 *  公开说明：
 *      本仓库为课程设计源码公开版本，不包含姓名、班级等个人信息。
 *      源码功能与本地版本一致，仅替换了此处的小组信息占位内容。
 *  文件说明：
 *      本文件是程序的全部源代码，采用“一个 .c 文件 + 多个函数”的
 *      组织方式，包含界面、输入校验、进制转换、步骤演示、批量转换、
 *      历史记录、CSV 导出和自检等功能。
 *
 *  编译方式（Code::Blocks 自带的 MinGW / 命令行）：
 *      gcc -std=c11 -Wall -Wextra -O2 base_converter.c -o base_converter
 *
 *  运行环境：
 *      Windows 10/11；程序启动时会自动把控制台切换为 UTF-8，
 *      并尝试开启 ANSI 颜色。推荐使用 Windows Terminal 或新版控制台。
 * ============================================================
 */

#define _CRT_SECURE_NO_WARNINGS

/*
 * MinGW 默认使用旧版微软 CRT，它对 %llu、%zu 这类 C99 格式支持不完整。
 * 定义这个宏后，MinGW 会改用自带的 printf 实现，64 位整数才能正确输出。
 */
#ifdef __MINGW32__
#ifndef __USE_MINGW_ANSI_STDIO
#define __USE_MINGW_ANSI_STDIO 1
#endif
#endif

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <limits.h>
#include <time.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#ifndef ENABLE_VIRTUAL_TERMINAL_PROCESSING
#define ENABLE_VIRTUAL_TERMINAL_PROCESSING 0x0004
#endif
#endif

/* ---------- 全局常量 ---------- */
#define MIN_BASE 2
#define MAX_BASE 36
#define MAX_INPUT 128
#define MAX_RESULT 128
#define MAX_HISTORY 100
#define BATCH_LIMIT 20
#define BOX_WIDTH 64
#define HISTORY_FILE "history.txt"
#define EXPORT_FILE "history.csv"

#define APP_NAME "数制工坊 · 进制转换器"

/* ---------- 颜色与终端状态 ---------- */
static int g_ansi = 0;          /* 终端是否支持并已开启 ANSI 颜色 */
static int g_has_console = 0;   /* 输出是否连接到真实控制台 */

/* 当终端不支持颜色时，这些宏会自动变成空字符串，不会输出乱码。 */
#define COLOR_RESET   (g_ansi ? "\x1b[0m" : "")
#define COLOR_BOLD    (g_ansi ? "\x1b[1m" : "")
#define COLOR_RED     (g_ansi ? "\x1b[91m" : "")
#define COLOR_GREEN   (g_ansi ? "\x1b[92m" : "")
#define COLOR_YELLOW  (g_ansi ? "\x1b[93m" : "")
#define COLOR_CYAN    (g_ansi ? "\x1b[96m" : "")
#define COLOR_GRAY    (g_ansi ? "\x1b[90m" : "")
#define COLOR_MAGENTA (g_ansi ? "\x1b[95m" : "")

#ifdef _WIN32
static UINT g_old_output_cp = 0; /* 保存原代码页，退出时恢复 */
#endif

/* ---------- 数据结构 ---------- */
typedef struct {
    int from_base;                 /* 原进制 */
    int to_base;                   /* 目标进制 */
    char input[MAX_INPUT];         /* 用户输入的原始数字串 */
    char result[MAX_RESULT];       /* 转换结果 */
    char time_text[32];            /* 转换时间 */
} HistoryItem;

static HistoryItem g_history[MAX_HISTORY];
static int g_history_count = 0;
static int g_history_warned = 0;

/* 核心解析函数在第三节定义，但输入函数里会先用到它，所以先声明。 */
static int parse_number(const char *text,
                        int base,
                        unsigned long long *out,
                        char *error,
                        size_t error_size);

/* ============================================================
 * 一、界面基础函数
 * ============================================================ */

/* 判断一个 Unicode 码点是否在控制台里占两个字符宽度。 */
static int is_wide_codepoint(int codepoint)
{
    return (codepoint >= 0x1100 && codepoint <= 0x115F) ||
           (codepoint >= 0x2E80 && codepoint <= 0xA4CF) ||
           (codepoint >= 0xAC00 && codepoint <= 0xD7A3) ||
           (codepoint >= 0xF900 && codepoint <= 0xFAFF) ||
           (codepoint >= 0xFE30 && codepoint <= 0xFE6F) ||
           (codepoint >= 0xFF00 && codepoint <= 0xFF60) ||
           (codepoint >= 0xFFE0 && codepoint <= 0xFFE6) ||
           (codepoint >= 0x1F300 && codepoint <= 0x1FAFF) ||
           (codepoint >= 0x20000 && codepoint <= 0x3FFFD);
}

/* 读取一个 UTF-8 字符占用的字节数。 */
static int utf8_bytes(unsigned char c)
{
    if ((c & 0x80) == 0) return 1;
    if ((c & 0xE0) == 0xC0) return 2;
    if ((c & 0xF0) == 0xE0) return 3;
    if ((c & 0xF8) == 0xF0) return 4;
    return 1;
}

/* 把 UTF-8 字节解码成 Unicode 码点。 */
static int utf8_value(const unsigned char *p, int bytes)
{
    if (bytes == 1) return p[0];
    if (bytes == 2) return ((p[0] & 0x1F) << 6) | (p[1] & 0x3F);
    if (bytes == 3) {
        return ((p[0] & 0x0F) << 12) |
               ((p[1] & 0x3F) << 6) |
               (p[2] & 0x3F);
    }
    return ((p[0] & 0x07) << 18) |
           ((p[1] & 0x3F) << 12) |
           ((p[2] & 0x3F) << 6) |
           (p[3] & 0x3F);
}

/*
 * 计算字符串在控制台中的显示宽度。
 * 汉字一般占两列，英文、数字占一列，制表线占一列。
 * 菜单边框的右侧能对齐，靠的就是这个函数。
 */
static int display_width(const char *text)
{
    const unsigned char *p = (const unsigned char *)text;
    int width = 0;

    while (*p != '\0') {
        int bytes = utf8_bytes(*p);
        int codepoint = utf8_value(p, bytes);
        width += is_wide_codepoint(codepoint) ? 2 : 1;
        p += bytes;
    }
    return width;
}

/* 开启控制台 UTF-8 和 ANSI 颜色。 */
static void enable_console(void)
{
#ifdef _WIN32
    g_old_output_cp = GetConsoleOutputCP();
    SetConsoleOutputCP(CP_UTF8);
    SetConsoleTitleW(L"数制工坊 · 进制转换器");

    {
        HANDLE hOut = GetStdHandle(STD_OUTPUT_HANDLE);
        DWORD mode = 0;
        if (hOut != INVALID_HANDLE_VALUE && GetConsoleMode(hOut, &mode)) {
            g_has_console = 1;
            if (SetConsoleMode(hOut, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING)) {
                g_ansi = 1;
            }
        }
    }
#else
    g_has_console = 1;
    g_ansi = 1;
#endif
}

/* 退出前恢复原代码页，避免影响同一个窗口里后续的其他程序。 */
static void restore_console(void)
{
#ifdef _WIN32
    if (g_old_output_cp != 0) {
        SetConsoleOutputCP(g_old_output_cp);
    }
#endif
}

/* 清屏：真实控制台才清屏；重定向输出时不清屏，方便自动化测试。 */
static void clear_screen(void)
{
#ifdef _WIN32
    if (!g_has_console) return;
    if (g_ansi) {
        printf("\x1b[2J\x1b[3J\x1b[H");
    } else {
        system("cls");
    }
#else
    printf("\x1b[2J\x1b[H");
#endif
}

/* 打印一条横线。 */
static void print_repeat(const char *unit, int count)
{
    int i;
    for (i = 0; i < count; ++i) {
        printf("%s", unit);
    }
}

static void box_top(void)
{
    printf("%s╭", COLOR_CYAN);
    print_repeat("─", BOX_WIDTH);
    printf("╮%s\n", COLOR_RESET);
}

static void box_separator(void)
{
    printf("%s├", COLOR_CYAN);
    print_repeat("─", BOX_WIDTH);
    printf("┤%s\n", COLOR_RESET);
}

static void box_bottom(void)
{
    printf("%s╰", COLOR_CYAN);
    print_repeat("─", BOX_WIDTH);
    printf("╯%s\n", COLOR_RESET);
}

/* 在框内靠左打印一行文字，并自动补齐右侧空格。 */
static void box_line(const char *text)
{
    int width = display_width(text);
    int pad = BOX_WIDTH - 2 - width;
    if (pad < 0) pad = 0;

    printf("%s│%s %s", COLOR_CYAN, COLOR_RESET, text);
    printf("%*s ", pad, "");
    printf("%s│%s\n", COLOR_CYAN, COLOR_RESET);
}

/* 在框内居中打印一行文字。 */
static void box_center(const char *text, const char *color)
{
    int width = display_width(text);
    int pad = BOX_WIDTH - width;
    int left;
    int right;

    if (pad < 0) pad = 0;
    left = pad / 2;
    right = pad - left;

    printf("%s│%s", COLOR_CYAN, COLOR_RESET);
    printf("%*s", left, "");
    printf("%s%s%s", color, text, COLOR_RESET);
    printf("%*s", right, "");
    printf("%s│%s\n", COLOR_CYAN, COLOR_RESET);
}

/* 打印带编号和说明的菜单项，第二列会自动对齐。 */
static void print_menu_item(const char *key,
                            const char *label,
                            const char *description)
{
    char line[160];
    int label_width = display_width(label);
    int pad = 18 - label_width;
    if (pad < 0) pad = 0;

    snprintf(line, sizeof(line), "[%s] %s%*s  %s",
             key, label, pad, "", description);
    box_line(line);
}

/* 子页面共用的小标题：品牌 + 当前功能名称。 */
static void print_screen_header(const char *title)
{
    box_top();
    box_center(APP_NAME, COLOR_CYAN);
    box_center("C 语言课程设计 · 支持 2-36 进制", COLOR_GRAY);
    box_separator();
    box_center(title, COLOR_YELLOW);
    box_bottom();
}

static void print_error(const char *message)
{
    printf("%s错误：%s%s\n", COLOR_RED, message, COLOR_RESET);
}

static void print_success(const char *message)
{
    printf("%s%s%s\n", COLOR_GREEN, message, COLOR_RESET);
}

/* ============================================================
 * 二、输入函数
 * ============================================================ */

/*
 * 读取一整行，并去掉末尾的换行。
 * 返回值：
 *   0：输入结束（EOF）
 *   1：读取成功
 *   2：一行太长，缓冲区装不下
 */
static int read_line(char *buffer, size_t size)
{
    size_t length;

    if (size == 0 || fgets(buffer, (int)size, stdin) == NULL) {
        return 0;
    }

    length = strlen(buffer);
    if (length > 0 && buffer[length - 1] == '\n') {
        buffer[--length] = '\0';
    } else {
        int ch;
        int extra = 0;
        while ((ch = getchar()) != '\n' && ch != EOF) {
            extra = 1;
        }
        if (extra) {
            return 2; /* 说明后面还有字符，输入被截断了 */
        }
    }

    if (length > 0 && buffer[length - 1] == '\r') {
        buffer[--length] = '\0';
    }
    return 1;
}

/* 去掉字符串首尾的空格、制表符和回车。 */
static void trim_inplace(char *text)
{
    size_t start = 0;
    size_t end = strlen(text);
    size_t length;

    while (start < end &&
           (text[start] == ' ' || text[start] == '\t' ||
            text[start] == '\r' || text[start] == '\n')) {
        ++start;
    }
    while (end > start &&
           (text[end - 1] == ' ' || text[end - 1] == '\t' ||
            text[end - 1] == '\r' || text[end - 1] == '\n')) {
        --end;
    }

    length = end - start;
    if (start != 0) {
        memmove(text, text + start, length);
    }
    text[length] = '\0';
}

/* 读取一个 2-36 之间的进制；输入 0 或直接回车表示取消。 */
static int read_base(const char *prompt)
{
    char line[64];

    while (1) {
        char *end = NULL;
        long value;

        printf("%s%s%s", COLOR_YELLOW, prompt, COLOR_RESET);
        fflush(stdout);

        {
            int status = read_line(line, sizeof(line));
            if (status == 0) return 0;
            if (status == 2) {
                print_error("输入太长，请重新输入。");
                continue;
            }
        }

        trim_inplace(line);
        if (line[0] == '\0') {
            printf("%s已取消，返回上一级。%s\n", COLOR_GRAY, COLOR_RESET);
            return 0;
        }

        value = strtol(line, &end, 10);
        if (end != line && *end == '\0') {
            if (value == 0) {
                printf("%s已取消，返回上一级。%s\n", COLOR_GRAY, COLOR_RESET);
                return 0;
            }
            if (value >= MIN_BASE && value <= MAX_BASE) {
                return (int)value;
            }
        }
        print_error("进制必须是 2-36 之间的整数；输入 0 可取消。");
    }
}

/*
 * 读取一个指定进制的数字，直到合法或用户取消。
 * 返回 1 表示得到合法数字，返回 0 表示取消/EOF。
 * 成功时，原始字符串存入 text，十进制值存入 *value。
 */
static int read_number_until_valid(const char *prompt,
                                   int base,
                                   char *text,
                                   size_t text_size,
                                   unsigned long long *value)
{
    char line[MAX_INPUT];

    while (1) {
        char error[180];
        int status;

        printf("%s%s%s", COLOR_YELLOW, prompt, COLOR_RESET);
        fflush(stdout);

        status = read_line(line, sizeof(line));
        if (status == 0) return 0;
        if (status == 2) {
            print_error("输入太长（最多 127 个字符），请重新输入。");
            continue;
        }

        trim_inplace(line);
        if (line[0] == '\0') {
            printf("%s已取消输入。%s\n", COLOR_GRAY, COLOR_RESET);
            return 0;
        }

        if (parse_number(line, base, value, error, sizeof(error))) {
            snprintf(text, text_size, "%s", line);
            return 1;
        }
        print_error(error);
        printf("请重新输入，或直接按 Enter 取消。\n");
    }
}

/* 读取一位菜单编号，返回 -1 表示 EOF，返回 -2 表示输入无效。 */
static int read_menu_choice(int max_choice)
{
    char line[32];
    int status;

    printf("%s请输入菜单编号：%s", COLOR_YELLOW, COLOR_RESET);
    fflush(stdout);

    status = read_line(line, sizeof(line));
    if (status == 0) return -1;
    if (status == 2) return -2;

    trim_inplace(line);
    if (strlen(line) == 1 && line[0] >= '0' && line[0] <= '9') {
        int value = line[0] - '0';
        if (value <= max_choice) {
            return value;
        }
    }
    return -2;
}

/* 等待用户按回车。 */
static void pause_screen(void)
{
    char dummy[16];
    printf("\n%s按 Enter 返回...%s", COLOR_GRAY, COLOR_RESET);
    fflush(stdout);
    read_line(dummy, sizeof(dummy));
}

/* ============================================================
 * 三、核心算法
 * ============================================================ */

static const char DIGITS[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

/* 把字符转换成数字值：'0'-'9'→0-9，'A'-'Z'/'a'-'z'→10-35。 */
static int digit_value(char ch)
{
    if (ch >= '0' && ch <= '9') return ch - '0';
    if (ch >= 'A' && ch <= 'Z') return ch - 'A' + 10;
    if (ch >= 'a' && ch <= 'z') return ch - 'a' + 10;
    return -1;
}

/*
 * 把字符串按 base 进制解析成十进制整数。
 *
 * 算法：从最高位开始，重复执行
 *       value = value * base + 当前位数字
 * 每算一步都检查是否超过 unsigned long long 的最大值。
 *
 * 成功返回 1，失败返回 0，并把原因写进 error。
 */
static int parse_number(const char *text,
                        int base,
                        unsigned long long *out,
                        char *error,
                        size_t error_size)
{
    unsigned long long value = 0;
    size_t i;

    if (base < MIN_BASE || base > MAX_BASE) {
        snprintf(error, error_size, "进制超出范围（只能是 2-36）。");
        return 0;
    }
    if (text[0] == '\0') {
        snprintf(error, error_size, "输入不能为空。");
        return 0;
    }

    for (i = 0; text[i] != '\0'; ++i) {
        int digit;

        if (text[i] == '-') {
            snprintf(error, error_size, "本程序只处理非负整数，不能包含负号。");
            return 0;
        }

        digit = digit_value(text[i]);
        if (digit < 0) {
            snprintf(error, error_size,
                     "第 %d 位字符不是合法数字（只允许 0-9、A-Z，大小写均可）。",
                     (int)(i + 1));
            return 0;
        }
        if (digit >= base) {
            snprintf(error, error_size,
                     "第 %d 位数字 '%c' 超出了 %d 进制的数字范围。",
                     (int)(i + 1), text[i], base);
            return 0;
        }

        /* 计算 value * base + digit 之前，先判断会不会溢出。 */
        if (value > (ULLONG_MAX - (unsigned long long)digit) /
                        (unsigned long long)base) {
            snprintf(error, error_size,
                     "数值超出 64 位无符号整数范围（最大值为 18446744073709551615）。");
            return 0;
        }
        value = value * (unsigned long long)base +
                (unsigned long long)digit;
    }

    *out = value;
    return 1;
}

/*
 * 把十进制整数转换成 base 进制字符串。
 * 算法：不断除以 base，记录余数，最后把余数倒序排列。
 */
static void value_to_base(unsigned long long value,
                          int base,
                          char *result)
{
    char temp[MAX_RESULT];
    int count = 0;
    int i;

    if (base < MIN_BASE || base > MAX_BASE) {
        strcpy(result, "?");
        return;
    }
    if (value == 0) {
        strcpy(result, "0");
        return;
    }

    while (value > 0) {
        int remainder = (int)(value % (unsigned long long)base);
        temp[count] = DIGITS[remainder];
        ++count;
        value /= (unsigned long long)base;
    }

    for (i = 0; i < count; ++i) {
        result[i] = temp[count - 1 - i];
    }
    result[count] = '\0';
}

/* 返回中文进制名称，例如“十六进制”。 */
static const char *base_name_zh(int base, char *buffer, size_t buffer_size)
{
    switch (base) {
        case 2:  return "二进制";
        case 8:  return "八进制";
        case 10: return "十进制";
        case 16: return "十六进制";
        default:
            snprintf(buffer, buffer_size, "%d 进制", base);
            return buffer;
    }
}

/* 显示一次普通转换的结果。 */
static void show_conversion(const char *input,
                            int from_base,
                            int to_base,
                            unsigned long long decimal_value,
                            const char *result)
{
    char from_name[32];
    char to_name[32];

    printf("\n");
    printf("%s  原值：%s%s%s", COLOR_CYAN, COLOR_BOLD, input, COLOR_RESET);
    printf("%s  [%s]%s\n", COLOR_GRAY,
           base_name_zh(from_base, from_name, sizeof(from_name)), COLOR_RESET);
    printf("  十进制中间值：%llu\n", decimal_value);
    printf("%s  结果：%s%s%s", COLOR_GREEN, COLOR_BOLD, result, COLOR_RESET);
    printf("%s  [%s]%s\n", COLOR_GRAY,
           base_name_zh(to_base, to_name, sizeof(to_name)), COLOR_RESET);
    printf("  等式：%s(%d) = %s(%d)\n", input, from_base, result, to_base);
}

/* ============================================================
 * 四、历史记录：内存保存 + 文件持久化
 * ============================================================ */

/* 把内存中的全部历史记录写回 history.txt。 */
static int history_save(void)
{
    FILE *file = fopen(HISTORY_FILE, "w");
    int i;

    if (file == NULL) return 0;

    fprintf(file, "# base_converter history: from|to|input|result|time\n");
    for (i = 0; i < g_history_count; ++i) {
        fprintf(file, "%d|%d|%s|%s|%s\n",
                g_history[i].from_base,
                g_history[i].to_base,
                g_history[i].input,
                g_history[i].result,
                g_history[i].time_text);
    }

    if (fclose(file) != 0) return 0;
    return 1;
}

/* 程序启动时读取 history.txt；格式不对的行会被跳过。 */
static void history_load(void)
{
    FILE *file = fopen(HISTORY_FILE, "r");
    char line[600];

    if (file == NULL) return;

    while (g_history_count < MAX_HISTORY && fgets(line, sizeof(line), file) != NULL) {
        int from_base;
        int to_base;
        char input[MAX_INPUT];
        char result[MAX_RESULT];
        char time_text[32];

        if (line[0] == '#') continue;

        if (sscanf(line, "%d|%d|%127[^|]|%127[^|]|%31[^\r\n]",
                   &from_base, &to_base, input, result, time_text) == 5) {
            if (from_base >= MIN_BASE && from_base <= MAX_BASE &&
                to_base >= MIN_BASE && to_base <= MAX_BASE) {
                HistoryItem *item = &g_history[g_history_count];
                item->from_base = from_base;
                item->to_base = to_base;
                snprintf(item->input, sizeof(item->input), "%s", input);
                snprintf(item->result, sizeof(item->result), "%s", result);
                snprintf(item->time_text, sizeof(item->time_text), "%s", time_text);
                ++g_history_count;
            }
        }
    }
    fclose(file);
}

/*
 * 新增一条历史记录。
 * 记录满 100 条时，删除最旧的一条，保留最新的 100 条。
 * 每次新增后立即写文件，程序异常关闭也不会丢掉已经记录的数据。
 */
static void history_add(const char *input,
                        int from_base,
                        int to_base,
                        const char *result)
{
    HistoryItem item;
    time_t now;
    struct tm *local_time;

    memset(&item, 0, sizeof(item));
    item.from_base = from_base;
    item.to_base = to_base;
    snprintf(item.input, sizeof(item.input), "%s", input);
    snprintf(item.result, sizeof(item.result), "%s", result);

    now = time(NULL);
    local_time = localtime(&now);
    if (local_time != NULL) {
        if (strftime(item.time_text, sizeof(item.time_text),
                     "%Y-%m-%d %H:%M:%S", local_time) == 0) {
            snprintf(item.time_text, sizeof(item.time_text), "%s",
                     "1970-01-01 00:00:00");
        }
    } else {
        snprintf(item.time_text, sizeof(item.time_text), "%s",
                 "1970-01-01 00:00:00");
    }

    if (g_history_count >= MAX_HISTORY) {
        memmove(&g_history[0], &g_history[1],
                sizeof(HistoryItem) * (MAX_HISTORY - 1));
        g_history_count = MAX_HISTORY - 1;
    }

    g_history[g_history_count] = item;
    ++g_history_count;

    if (!history_save() && !g_history_warned) {
        g_history_warned = 1;
        printf("%s提示：无法写入 %s，本次历史只保存在内存中。%s\n",
               COLOR_YELLOW, HISTORY_FILE, COLOR_RESET);
    }
}

static void history_show(void)
{
    int i;

    if (g_history_count == 0) {
        printf("%s暂无历史记录。%s\n", COLOR_GRAY, COLOR_RESET);
        return;
    }

    printf("\n%s  #   TIME                 FROM  INPUT                TO    RESULT%s\n",
           COLOR_CYAN, COLOR_RESET);
    for (i = 0; i < g_history_count; ++i) {
        printf(" %-3d  %-19s  %-4d  %-20s  %-4d  %s\n",
               i + 1,
               g_history[i].time_text,
               g_history[i].from_base,
               g_history[i].input,
               g_history[i].to_base,
               g_history[i].result);
    }
    printf("\n%s共 %d 条记录，最多保存 %d 条。%s\n",
           COLOR_GRAY, g_history_count, MAX_HISTORY, COLOR_RESET);
}

/* 导出 CSV 文件；开头的 BOM 是为了让 Excel 正确识别 UTF-8 中文。 */
static void history_export(void)
{
    FILE *file;
    unsigned char bom[3] = {0xEF, 0xBB, 0xBF};
    int i;

    if (g_history_count == 0) {
        printf("%s暂无历史记录，无需导出。%s\n", COLOR_GRAY, COLOR_RESET);
        return;
    }

    file = fopen(EXPORT_FILE, "w");
    if (file == NULL) {
        print_error("无法创建导出文件，请检查文件夹是否可写。");
        return;
    }

    fwrite(bom, sizeof(bom[0]), 3, file);
    fprintf(file, "序号,时间,原进制,原值,目标进制,结果\n");
    for (i = 0; i < g_history_count; ++i) {
        fprintf(file, "%d,%s,%d,%s,%d,%s\n",
                i + 1,
                g_history[i].time_text,
                g_history[i].from_base,
                g_history[i].input,
                g_history[i].to_base,
                g_history[i].result);
    }

    if (fclose(file) != 0) {
        print_error("写入导出文件时发生错误。");
        return;
    }

    printf("%s已导出到当前文件夹的 %s，可直接用 Excel 打开。%s\n",
           COLOR_GREEN, EXPORT_FILE, COLOR_RESET);
}

static void history_clear(void)
{
    char answer[16];

    printf("%s确定要清空全部 %d 条历史记录吗？输入 y 确认，其他内容取消：%s",
           COLOR_YELLOW, g_history_count, COLOR_RESET);
    fflush(stdout);
    if (read_line(answer, sizeof(answer)) == 0) {
        return;
    }
    trim_inplace(answer);

    if (strcmp(answer, "y") == 0 || strcmp(answer, "Y") == 0) {
        g_history_count = 0;
        if (history_save()) {
            print_success("历史记录已清空。");
        } else {
            print_error("内存已清空，但重写 history.txt 失败。");
        }
    } else {
        printf("%s已取消清空操作。%s\n", COLOR_GRAY, COLOR_RESET);
    }
}

/* ============================================================
 * 五、各个功能模块
 * ============================================================ */

/* 功能 1：自定义进制转换。 */
static void function_custom_convert(void)
{
    int from_base;
    int to_base;
    char input[MAX_INPUT];
    char result[MAX_RESULT];
    char prompt[160];
    unsigned long long decimal_value;

    clear_screen();
    print_screen_header("自定义进制转换");
    printf("\n%s常用：2 二进制 | 8 八进制 | 10 十进制 | 16 十六进制；支持 2-36 任意进制。%s\n\n",
           COLOR_GRAY, COLOR_RESET);

    from_base = read_base("请输入原进制（2-36，输入 0 取消）：");
    if (from_base == 0) return;

    to_base = read_base("请输入目标进制（2-36，输入 0 取消）：");
    if (to_base == 0) return;

    snprintf(prompt, sizeof(prompt),
             "请输入 %d 进制数（直接按 Enter 取消）：", from_base);

    if (!read_number_until_valid(prompt, from_base, input,
                                 sizeof(input), &decimal_value)) {
        return;
    }

    value_to_base(decimal_value, to_base, result);
    show_conversion(input, from_base, to_base, decimal_value, result);
    history_add(input, from_base, to_base, result);
    printf("\n%s本次转换已写入历史记录。%s\n", COLOR_GRAY, COLOR_RESET);
    pause_screen();
}

/* 功能 2：常用进制速览。 */
static void function_common_view(void)
{
    int from_base;
    char input[MAX_INPUT];
    char result[4][MAX_RESULT];
    const int target_bases[4] = {2, 8, 10, 16};
    unsigned long long decimal_value;
    char prompt[160];
    int i;

    clear_screen();
    print_screen_header("常用进制速览");
    printf("\n%s输入一个数，一次查看它在 2、8、10、16 进制下的写法。%s\n\n",
           COLOR_GRAY, COLOR_RESET);

    from_base = read_base("请输入原进制（2-36，输入 0 取消）：");
    if (from_base == 0) return;

    snprintf(prompt, sizeof(prompt),
             "请输入 %d 进制数（直接按 Enter 取消）：", from_base);
    if (!read_number_until_valid(prompt, from_base, input,
                                 sizeof(input), &decimal_value)) {
        return;
    }

    for (i = 0; i < 4; ++i) {
        value_to_base(decimal_value, target_bases[i], result[i]);
    }

    printf("\n%s  十进制中间值：%llu%s\n\n",
           COLOR_CYAN, decimal_value, COLOR_RESET);
    printf("  %sBIN%s  %s\n", COLOR_CYAN, COLOR_RESET, result[0]);
    printf("  %sOCT%s  %s\n", COLOR_CYAN, COLOR_RESET, result[1]);
    printf("  %sDEC%s  %s\n", COLOR_CYAN, COLOR_RESET, result[2]);
    printf("  %sHEX%s  %s\n", COLOR_CYAN, COLOR_RESET, result[3]);

    printf("\n%s提示：速览功能只用于查看，不写入历史记录。%s\n",
           COLOR_GRAY, COLOR_RESET);
    pause_screen();
}

/* 功能 3：转换过程演示。 */
static void function_demo(void)
{
    int from_base;
    int to_base;
    char input[MAX_INPUT];
    char result[MAX_RESULT];
    char prompt[160];
    char remainders[MAX_RESULT];
    unsigned long long decimal_value;
    unsigned long long accumulator = 0;
    unsigned long long temp;
    size_t i;
    int remainder_count = 0;

    clear_screen();
    print_screen_header("转换过程演示");
    printf("\n%s先“按位展开”变成十进制，再“连续除以目标进制”得到结果。%s\n\n",
           COLOR_GRAY, COLOR_RESET);

    from_base = read_base("请输入原进制（2-36，输入 0 取消）：");
    if (from_base == 0) return;

    to_base = read_base("请输入目标进制（2-36，输入 0 取消）：");
    if (to_base == 0) return;

    snprintf(prompt, sizeof(prompt),
             "请输入 %d 进制数（直接按 Enter 取消）：", from_base);
    if (!read_number_until_valid(prompt, from_base, input,
                                 sizeof(input), &decimal_value)) {
        return;
    }

    printf("\n%s【第一步】把原数按位展开为十进制%s\n", COLOR_CYAN, COLOR_RESET);
    printf("  规则：从左到右，每一步执行“当前值 × 原进制 + 当前位”。\n");
    for (i = 0; input[i] != '\0'; ++i) {
        int digit = digit_value(input[i]);
        unsigned long long next =
            accumulator * (unsigned long long)from_base +
            (unsigned long long)digit;
        printf("  第 %2d 位 %c：%llu × %d + %d = %llu\n",
               (int)(i + 1), input[i], accumulator, from_base, digit, next);
        accumulator = next;
    }
    printf("  所以 %s(%d) = %llu(10)\n", input, from_base, decimal_value);

    value_to_base(decimal_value, to_base, result);

    printf("\n%s【第二步】把十进制结果连续除以 %d，记录余数%s\n",
           COLOR_CYAN, to_base, COLOR_RESET);
    if (decimal_value == 0) {
        printf("  0 除以任何正整数的商和余数都是 0，0 的任意进制表示就是 0。\n");
    } else {
        temp = decimal_value;
        while (temp > 0) {
            unsigned long long quotient = temp / (unsigned long long)to_base;
            int remainder = (int)(temp % (unsigned long long)to_base);
            remainders[remainder_count] = DIGITS[remainder];
            ++remainder_count;
            printf("  %llu ÷ %d = %llu … 余 %d（记作 %c）\n",
                   temp, to_base, quotient, remainder, DIGITS[remainder]);
            temp = quotient;
        }

        printf("  余数从下往上读：");
        for (i = 0; i < (size_t)remainder_count; ++i) {
            printf("%c", remainders[remainder_count - 1 - (int)i]);
        }
        printf("，所以结果是 %s。\n", result);
    }

    printf("\n%s【第三步】最终结果%s\n", COLOR_CYAN, COLOR_RESET);
    show_conversion(input, from_base, to_base, decimal_value, result);
    history_add(input, from_base, to_base, result);
    printf("\n%s本次演示已写入历史记录。%s\n", COLOR_GRAY, COLOR_RESET);
    pause_screen();
}

/* 功能 4：批量转换。 */
static void function_batch(void)
{
    char count_line[32];
    char prompt[160];
    char inputs[BATCH_LIMIT][MAX_INPUT];
    char outputs[BATCH_LIMIT][MAX_RESULT];
    int from_base;
    int to_base;
    int count = 0;
    int success = 0;
    int i;

    clear_screen();
    print_screen_header("批量转换");
    printf("\n%s一次最多处理 %d 条数据；每条输入中直接按 Enter 可提前结束。%s\n\n",
           COLOR_GRAY, BATCH_LIMIT, COLOR_RESET);

    from_base = read_base("请输入原进制（2-36，输入 0 取消）：");
    if (from_base == 0) return;

    to_base = read_base("请输入目标进制（2-36，输入 0 取消）：");
    if (to_base == 0) return;

    while (1) {
        char *end = NULL;
        long value;

        printf("%s请输入本次要转换的数量（1-%d，输入 0 取消）：%s",
               COLOR_YELLOW, BATCH_LIMIT, COLOR_RESET);
        fflush(stdout);
        if (read_line(count_line, sizeof(count_line)) == 0) return;
        trim_inplace(count_line);
        if (count_line[0] == '\0') {
            printf("%s已取消。%s\n", COLOR_GRAY, COLOR_RESET);
            return;
        }
        value = strtol(count_line, &end, 10);
        if (end != count_line && *end == '\0') {
            if (value == 0) {
                printf("%s已取消。%s\n", COLOR_GRAY, COLOR_RESET);
                return;
            }
            if (value >= 1 && value <= BATCH_LIMIT) {
                count = (int)value;
                break;
            }
        }
        print_error("数量必须是 1-20 之间的整数；输入 0 可取消。");
    }

    for (i = 0; i < count; ++i) {
        unsigned long long decimal_value;

        printf("\n%s第 %d / %d 条%s\n", COLOR_CYAN, i + 1, count, COLOR_RESET);
        snprintf(prompt, sizeof(prompt),
                 "请输入第 %d 条 %d 进制数（Enter 结束）：", i + 1, from_base);

        if (!read_number_until_valid(prompt, from_base, inputs[success],
                                     sizeof(inputs[success]), &decimal_value)) {
            break;
        }

        value_to_base(decimal_value, to_base, outputs[success]);
        printf("%s  结果：%s%s%s  [%d 进制]%s\n",
               COLOR_GREEN, COLOR_BOLD, outputs[success], COLOR_RESET,
               to_base, COLOR_RESET);
        history_add(inputs[success], from_base, to_base, outputs[success]);
        ++success;
    }

    printf("\n");
    if (success == 0) {
        printf("%s本次没有完成任何转换。%s\n", COLOR_GRAY, COLOR_RESET);
    } else {
        printf("%s%s 批量转换汇总  %s\n", COLOR_CYAN, COLOR_BOLD, COLOR_RESET);
        printf("  %-3s %-20s %s\n", "#", "INPUT", "RESULT");
        for (i = 0; i < success; ++i) {
            printf("  %-3d %-20s %s\n", i + 1, inputs[i], outputs[i]);
        }
        printf("\n%s成功转换 %d 条，已全部写入历史记录。%s\n",
               COLOR_GREEN, success, COLOR_RESET);
    }
    pause_screen();
}

/* 历史记录子菜单。 */
static void function_history_menu(void)
{
    while (1) {
        int choice;
        char info[120];

        clear_screen();
        print_screen_header("历史记录");
        snprintf(info, sizeof(info),
                 "当前共有 %d / %d 条记录，保存在 %s。",
                 g_history_count, MAX_HISTORY, HISTORY_FILE);
        printf("\n%s%s%s\n\n", COLOR_GRAY, info, COLOR_RESET);

        box_top();
        print_menu_item("1", "查看历史记录", "按时间顺序显示全部记录");
        print_menu_item("2", "导出 CSV", "导出为 Excel 可打开的文件");
        print_menu_item("3", "清空历史记录", "删除全部记录，需再次确认");
        print_menu_item("0", "返回主菜单", "回到上一级菜单");
        box_bottom();

        choice = read_menu_choice(3);
        if (choice == -1) return;
        if (choice == -2) {
            print_error("请输入 0-3 中的一位数字。");
            pause_screen();
            continue;
        }
        if (choice == 0) return;

        clear_screen();
        print_screen_header("历史记录");
        printf("\n");
        if (choice == 1) {
            history_show();
        } else if (choice == 2) {
            history_export();
        } else if (choice == 3) {
            history_clear();
        }
        pause_screen();
    }
}

/* 功能 5：程序自检。 */
static void function_self_test(void)
{
    typedef struct {
        const char *input;
        int from_base;
        int to_base;
        const char *expected;
    } ConversionCase;

    static const ConversionCase cases[] = {
        {"1011", 2, 10, "11"},
        {"255", 10, 16, "FF"},
        {"777", 8, 2, "111111111"},
        {"ZZ", 36, 10, "1295"},
        {"0", 10, 2, "0"},
        {"18446744073709551615", 10, 16, "FFFFFFFFFFFFFFFF"},
        {"FFFFFFFFFFFFFFFF", 16, 10, "18446744073709551615"},
        {"ff", 16, 8, "377"}
    };
    static const char *invalid_inputs[] = {"102", "G", "18446744073709551616", "-1"};
    static const int invalid_bases[] = {2, 16, 10, 10};

    int passed = 0;
    int total = 0;
    size_t i;

    clear_screen();
    print_screen_header("程序自检");
    printf("\n%s自动运行内置测试用例，结果只用于验证，不会写入历史记录。%s\n\n",
           COLOR_GRAY, COLOR_RESET);

    for (i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        char actual[MAX_RESULT];
        char error[180];
        unsigned long long value;

        ++total;
        if (!parse_number(cases[i].input, cases[i].from_base,
                          &value, error, sizeof(error))) {
            printf("  [%2d] %sFAIL%s  %s(%d) 解析失败：%s\n",
                   (int)i + 1, COLOR_RED, COLOR_RESET,
                   cases[i].input, cases[i].from_base, error);
            continue;
        }

        value_to_base(value, cases[i].to_base, actual);
        if (strcmp(actual, cases[i].expected) == 0) {
            ++passed;
            printf("  [%2d] %sPASS%s  %s(%d) -> %s(%d)\n",
                   (int)i + 1, COLOR_GREEN, COLOR_RESET,
                   cases[i].input, cases[i].from_base,
                   cases[i].expected, cases[i].to_base);
        } else {
            printf("  [%2d] %sFAIL%s  %s(%d) -> %s(%d)，实际为 %s\n",
                   (int)i + 1, COLOR_RED, COLOR_RESET,
                   cases[i].input, cases[i].from_base,
                   cases[i].expected, cases[i].to_base, actual);
        }
    }

    for (i = 0; i < sizeof(invalid_inputs) / sizeof(invalid_inputs[0]); ++i) {
        char error[180];
        unsigned long long value;

        ++total;
        if (!parse_number(invalid_inputs[i], invalid_bases[i],
                          &value, error, sizeof(error))) {
            ++passed;
            printf("  [%2d] %sPASS%s  非法输入 \"%s\"（%d 进制）被正确拒绝\n",
                   (int)i + 9, COLOR_GREEN, COLOR_RESET,
                   invalid_inputs[i], invalid_bases[i]);
        } else {
            printf("  [%2d] %sFAIL%s  非法输入 \"%s\"（%d 进制）未被拒绝\n",
                   (int)i + 9, COLOR_RED, COLOR_RESET,
                   invalid_inputs[i], invalid_bases[i]);
        }
    }

    printf("\n");
    if (passed == total) {
        printf("%s自检完成：%d / %d 项全部通过。%s\n",
               COLOR_GREEN, passed, total, COLOR_RESET);
    } else {
        printf("%s自检完成：%d / %d 项通过，请检查失败用例。%s\n",
               COLOR_RED, passed, total, COLOR_RESET);
    }
    pause_screen();
}

/* 功能 6：使用帮助。 */
static void function_help(void)
{
    clear_screen();
    print_screen_header("使用帮助");
    printf("\n%s一、输入规则%s\n", COLOR_CYAN, COLOR_RESET);
    printf("  1. 进制范围是 2-36；用 0-9 表示数值 0-9，用 A-Z 表示 10-35。\n");
    printf("  2. 字母不区分大小写，例如 ff 和 FF 等价；输出统一使用大写字母。\n");
    printf("  3. 数值范围是 0 到 18446744073709551615（64 位无符号整数）。\n");
    printf("  4. 不要输入 0x、0b 等前缀，不要输入负号，数字中间不要带空格。\n");
    printf("  5. 输入 0 可取消进制选择；数字输入时直接按 Enter 可取消。\n\n");

    printf("%s二、功能说明%s\n", COLOR_CYAN, COLOR_RESET);
    printf("  [1] 自定义进制转换：在任意两个 2-36 进制之间转换，并写入历史。\n");
    printf("  [2] 常用进制速览：一次查看 2/8/10/16 四种进制的结果（只读）。\n");
    printf("  [3] 转换过程演示：展示“按位展开”和“连续除法取余”的过程。\n");
    printf("  [4] 批量转换：一次处理最多 20 条数据。\n");
    printf("  [5] 历史记录：查看、导出 CSV、清空历史记录。\n");
    printf("  [6] 程序自检：运行 12 组测试用例，验证核心算法和异常处理。\n\n");

    printf("%s三、文件说明%s\n", COLOR_CYAN, COLOR_RESET);
    printf("  history.txt：程序自动保存的历史记录；\n");
    printf("  history.csv：在“历史记录”中导出的表格文件，可用 Excel 打开。\n");
    printf("  以上两个文件都会生成在程序当前所在的文件夹中。\n\n");

    printf("%s四、示例%s\n", COLOR_CYAN, COLOR_RESET);
    printf("  二进制 1011 -> 十进制 11；十进制 255 -> 十六进制 FF；\n");
    printf("  十六进制 1A3 -> 二进制 110100011；三十六进制 ZZ -> 十进制 1295。\n");
    pause_screen();
}

/* ============================================================
 * 六、主菜单与程序入口
 * ============================================================ */

static void print_main_menu(void)
{
    box_top();
    box_center(APP_NAME, COLOR_CYAN);
    box_center("C 语言课程设计 · 支持 2-36 进制", COLOR_GRAY);
    box_separator();
    box_center("主 菜 单", COLOR_YELLOW);
    box_separator();
    print_menu_item("1", "自定义进制转换", "2-36 进制任意互转");
    print_menu_item("2", "常用进制速览", "同时查看 2/8/10/16 进制");
    print_menu_item("3", "转换过程演示", "逐步展示计算过程");
    print_menu_item("4", "批量转换", "一次处理 1-20 条数据");
    print_menu_item("5", "历史记录", "查看 / 导出 / 清空");
    print_menu_item("6", "程序自检", "一键验证 12 组用例");
    print_menu_item("7", "使用帮助", "输入规则与功能说明");
    print_menu_item("0", "退出程序", "结束本次使用");
    box_bottom();
}

int main(void)
{
    enable_console();
    history_load();

    while (1) {
        int choice;

        clear_screen();
        print_main_menu();

        if (g_history_count > 0) {
            printf("\n%s已加载 %d 条历史记录（保存在 %s）。%s\n",
                   COLOR_GRAY, g_history_count, HISTORY_FILE, COLOR_RESET);
        } else {
            printf("\n%s当前没有历史记录。%s\n", COLOR_GRAY, COLOR_RESET);
        }

        choice = read_menu_choice(7);
        if (choice == -1) {
            printf("\n%s输入结束，程序退出。%s\n", COLOR_GRAY, COLOR_RESET);
            break;
        }
        if (choice == -2) {
            print_error("请输入 0-7 中的一位数字。");
            pause_screen();
            continue;
        }

        switch (choice) {
            case 0:
                printf("\n");
                clear_screen();
                printf("%s感谢使用 %s。\n", COLOR_CYAN, APP_NAME);
                printf("程序已安全退出。%s\n", COLOR_RESET);
                break;
            case 1:
                function_custom_convert();
                break;
            case 2:
                function_common_view();
                break;
            case 3:
                function_demo();
                break;
            case 4:
                function_batch();
                break;
            case 5:
                function_history_menu();
                break;
            case 6:
                function_self_test();
                break;
            case 7:
                function_help();
                break;
            default:
                break;
        }

        if (choice == 0) break;
    }

    restore_console();
    return 0;
}
